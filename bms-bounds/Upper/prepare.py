"""Materialize the adapted Lean machine from the pinned Goucher checkout.

The edition data contains local insertions and replacements. Unchanged
sections are read from the upstream git objects, including portions of four
support modules assembled from several upstream modules. The generated files
have private namespace prefixes and can coexist with the original compiler.
"""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
REVISION = "fd800eccc0d345f9d23dddbe86781d92c0de86b0"


def prepare(checkout, check_only=False):
    edition = json.loads((ROOT / "fork-edits.json").read_text(encoding="utf-8"))
    files = edition["files"]
    fork_names = {
        Path(path).stem: path.removesuffix(".lean").replace("/", ".")
        for path in files if "/" in path
    }
    namespaces = {f"Item1{name}": f"BM4Upper{name}" for name in fork_names}
    namespaces["Item1IntrinsicSevenCompiler"] = "BM4UpperIntrinsicSevenCompiler"
    names = re.compile(r"\b(" + "|".join(namespaces) + r")\b")

    def import_path(match):
        name = match.group(1)
        return "import " + fork_names.get(name, "Z2BM4.Source." + name)

    @cache
    def source(name):
        # Address the exact git object even if the checkout has local changes.
        spec = f"{REVISION}:Z2BM4/Source/{name}.lean"
        raw = subprocess.check_output(["git", "-C", str(checkout), "show", spec])
        code = raw.decode("utf-8").replace("\r\n", "\n")
        code = re.sub(r"^import Z2BM4\.Source\.(\w+)$", import_path, code, flags=re.M)
        return names.sub(lambda m: namespaces[m[0]], code).splitlines(keepends=True)

    for path, recipe in files.items():
        chunks = []
        if "base" in recipe:
            old = source(recipe["base"])
            start = 0
            for left, right, replacement in recipe["edits"]:
                chunks.extend(old[start:left])
                chunks.append(replacement)
                start = right
            chunks.extend(old[start:])
        else:
            for part in recipe["parts"]:
                if isinstance(part, str):
                    chunks.append(part)
                else:
                    name, start, end = part
                    chunks.extend(source(name)[start:end])
        output = "".join(chunks).encode("utf-8")
        if hashlib.sha256(output).hexdigest() != recipe["sha256"]:
            raise ValueError(f"Edition integrity check failed for {path}")
        target = ROOT / path
        if target.is_file() and target.read_bytes() == output:
            continue
        if check_only:
            raise SystemExit(f"Missing or stale generated source: {path}")
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as tmp:
            tmp.write(output)
        Path(tmp.name).replace(target)
    print(f"{'Verified' if check_only else 'Prepared'} {len(files)} generated upper-bound modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="local clone of apgoucher/z2_eq_bm4")
    parser.add_argument("--check", action="store_true", help="verify files without writing")
    args = parser.parse_args()
    prepare(args.checkout, args.check)
