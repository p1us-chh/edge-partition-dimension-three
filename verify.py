"""Check the frozen statements, build every root and audit the kernel reports."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "results"
FROZEN = ("Defs.lean", "Target.lean", "SanityCheck.lean")
MANIFEST_SHA256 = "1183efad9754038237c804f4c28261ae10b4883fc374c47d21d04a2f0addb635"
MAIN = ("houses_dimensions", "fork_tree_dimensions", "problem31_false", "unbounded_at_three")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def frozen_evidence():
    manifest = RESULTS / "frozen.sha256"
    if digest(manifest) != MANIFEST_SHA256:
        raise ValueError("the frozen manifest changed")
    expected = {}
    for line in manifest.read_text(encoding="ascii").splitlines():
        value, filename = line.split("  ")
        if filename in expected:
            raise ValueError("duplicate frozen entry")
        expected[filename] = value
    if tuple(expected) != FROZEN:
        raise ValueError("unexpected frozen filenames or order")
    for name, value in expected.items():
        if digest(ROOT / name) != value:
            raise ValueError("frozen source changed: " + name)
    lines = "".join(value + "  " + name + "\n" for name, value in expected.items())
    return lines + MANIFEST_SHA256 + "  results/frozen.sha256\n"


def lake_binary():
    path = shutil.which("lake")
    if path:
        return path
    filename = "lake.exe" if os.name == "nt" else "lake"
    fallback = Path.home() / ".elan" / "bin" / filename
    if fallback.is_file():
        return str(fallback)
    raise FileNotFoundError("lake needs to be on PATH, or installed in ~/.elan/bin")


def axioms(output):
    for name in MAIN:
        full = "EdgeDimensions." + name
        pattern = (r"'" + re.escape(full) + r"' (?:depends on axioms:\s*\[([^\]]*)\]"
                   r"|does not depend on any axioms)")
        matches = list(re.finditer(pattern, output))
        if len(matches) != 1:
            raise ValueError("expected one kernel report for " + full)
        used = {s.strip() for s in (matches[0].group(1) or "").split(",") if s.strip()}
        if not used <= ALLOWED:
            raise ValueError(full + " uses " + ", ".join(sorted(used - ALLOWED)))


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf8")
    RESULTS.mkdir(exist_ok=True)
    with (RESULTS / "lean-build.txt").open("w", encoding="utf8", newline="\n") as log:
        def record(s):
            log.write(s)
            log.flush()
            print(s, end="", flush=True)

        def run(args):
            record("$ lake " + " ".join(args) + "\n")
            proc = subprocess.run([lake_binary(), *args], cwd=ROOT, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf8", errors="strict")
            record(proc.stdout)
            record("[exit " + str(proc.returncode) + "]\n")
            if proc.returncode:
                raise RuntimeError("lake " + " ".join(args) + " failed")
            return proc.stdout

        try:
            record(frozen_evidence())
            packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf8"))["packages"]
            mathlib = next(p for p in packages if p["name"] == "mathlib")
            if mathlib["rev"] != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
                raise ValueError("mathlib lock differs from v4.36.0")
            record("mathlib " + mathlib["rev"] + "\n")
            for path in sorted(ROOT.glob("*.lean")):
                match = FORBIDDEN.search(path.read_text(encoding="utf8"))
                if match:
                    raise ValueError("forbidden declaration or tactic in " + path.name)
            version = run(["env", "lean", "--version"])
            if not re.search(r"\bversion 4\.36\.0(?:\b|,)", version):
                raise ValueError("expected Lean 4.36.0")
            run(["build"])
            for name in FROZEN:
                run(["env", "lean", name])
            axioms(run(["env", "lean", "Proof.lean"]))
            frozen_evidence()
            record("Frozen sources and all four kernel reports verified.\n")
        except Exception as error:
            record("Verification failed: " + str(error) + "\n")
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
