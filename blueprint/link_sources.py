#!/usr/bin/env python3
"""Link the generated blueprint to Lean sources; run after lake build and leanblueprint web."""

import html
import json
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import quote, unquote


def main():
    root = Path(__file__).resolve().parent.parent
    names = (root / "blueprint/lean_decls").read_text().splitlines()
    names = [name.strip() for name in names if name.strip()]
    query = """import BrickworkDesign
import Lean.DeclarationRange
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for s in NAMES do
    let name := s.toName
    let some idx := env.getModuleIdxFor? name | throwError "No module: {name}"
    let some ranges ← findDeclarationRanges? name | throwError "No source range: {name}"
    liftIO <| IO.println s!"SOURCE\\t{s}\\t{env.header.moduleNames[idx]!}\\t{ranges.selectionRange.pos.line}"
""".replace("NAMES", json.dumps(names, ensure_ascii=False))
    with tempfile.TemporaryDirectory(prefix="brickwork-source-links-") as temporary:
        source = Path(temporary) / "SourceLinks.lean"
        source.write_text(query)
        result = subprocess.run(
            ["lake", "env", "lean", str(source)], cwd=root,
            text=True, capture_output=True, check=True,
        )
    locations = {}
    for line in result.stdout.splitlines():
        if line.startswith("SOURCE\t"):
            _, name, module, number = line.split("\t")
            locations[name] = (Path(*module.split(".")).with_suffix(".lean"), int(number))
    missing = set(names) - locations.keys()
    if missing:
        raise RuntimeError(f"Missing declaration locations: {sorted(missing)}")

    manifest = json.loads((root / "lake-manifest.json").read_text())
    sources = [(root, "https://github.com/teng10/brickwork2design/blob/main")]
    for package in manifest["packages"]:
        if package["type"] != "git":
            continue
        subdir = package.get("subDir") or ""
        directory = root / manifest["packagesDir"] / package["name"] / subdir
        base = package["url"].removesuffix(".git") + "/blob/" + package["rev"]
        if subdir:
            base += "/" + quote(subdir, safe="/")
        sources.append((directory, base))
    urls = {}
    for name, (path, number) in locations.items():
        owners = [(directory, base) for directory, base in sources if (directory / path).is_file()]
        if len(owners) != 1:
            raise RuntimeError(f"Expected one source owner for {name}: {path}")
        directory, base = owners[0]
        if not 1 <= number <= len((directory / path).read_text().splitlines()):
            raise RuntimeError(f"Invalid source line for {name}: {path}:{number}")
        urls[name] = f"{base}/{quote(path.as_posix(), safe='/')}#L{number}"

    link = re.compile(
        r'(\shref=")' + re.escape("https://leanprover-community.github.io/mathlib4_docs/find/#doc/")
        + r'([^"]+)(")'
    )

    def replace(match):
        name = unquote(html.unescape(match[2]))
        if name not in urls:
            raise RuntimeError(f"Undeclared Lean link in generated HTML: {name}")
        return match[1] + html.escape(urls[name], quote=True) + match[3]

    hrefs = set()
    updates = []
    for page in sorted((root / "blueprint/web").rglob("*.html")):
        original = page.read_text()
        updated = link.sub(replace, original)
        if "find/#doc/" in updated:
            raise RuntimeError(f"Unresolved generated Lean URL in {page}")
        hrefs.update(html.unescape(url) for url in re.findall(r'href="([^"]*)"', updated))
        if updated != original:
            updates.append((page, updated))
    seen = {name for name, url in urls.items() if url in hrefs}
    missing = set(names) - seen
    if missing:
        raise RuntimeError(f"Declarations missing from generated HTML: {sorted(missing)}")
    for page, updated in updates:
        page.write_text(updated)
    print(f"Linked {len(seen)} Lean declarations; updated {len(updates)} HTML files.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.stdout + error.stderr) from error
    except (OSError, ValueError, RuntimeError) as error:
        raise SystemExit(str(error)) from error
