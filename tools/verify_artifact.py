"""Check the recorded release, proof index and manuscript. This does not run Lean."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def require(value, message):
    if not value:
        raise SystemExit(message)


def read_text(path):
    return (ROOT / path).read_text(encoding="utf-8")


def checksum(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def check_proof(record):
    file = record["artifact"]
    source = record["source"]
    require(checksum(file) == source["sha256"], "Proof differs from the verified source")
    require((ROOT / file).stat().st_size == source["bytes"], "Wrong byte count")
    lines = read_text(file).splitlines()
    require(len(lines) == source["lines"], "Wrong line count")
    imports = [s[7:].strip() for s in lines if s.startswith("import ")]
    require(imports == source["imports"] == ["Mathlib"], "Unexpected import list")
    for path, expected in record["pins"].items():
        require(checksum(path) == expected, f"Project input changed: {path}")
    packages = json.loads(read_text("lake-manifest.json"))["packages"]
    require(all(re.fullmatch("[0-9a-f]{40}", p["rev"]) for p in packages), "Unpinned package")
    pins = {p["name"]: p["rev"] for p in packages}
    require(pins["mathlib"] == record["mathlib"]["commit"], "Unexpected Mathlib commit")
    require(read_text("lean-toolchain").strip() == "leanprover/lean4:v" + record["lean"]["version"],
            "Unexpected Lean version")
    require(all(c["exit"] == 0 for c in record["checks"]), "Unsuccessful check in record")
    expected = {"Classical.choice", "Quot.sound", "propext"}
    closure = record["closure"]
    require(closure["unsafe"] == closure["partial"] == 0, "Unexpected record for unsafe or partial")
    require(set(closure["axioms"]) == expected, "Unexpected axioms recorded for closure")
    for check in record["axiom_checks"]:
        require(set(check["axioms"]) == expected, f"Unexpected record for {check['target']}")
        require("#print axioms " + check["target"] in lines, "Axiom command missing")
    print(f"Proof matches the recorded SHA-256 ({len(lines):,} lines).")
    print(f"Checked the toolchain and manifest with {len(pins)} pinned packages.")
    return lines


def check_index(record, lean):
    index = json.loads(read_text("docs/proof-map.json"))
    require(index["sha256"] == record["source"]["sha256"], "Proof index hash mismatch")
    require(set(index["roots"].values()) == {a["target"] for a in record["axiom_checks"]},
            "Unexpected proof index targets")
    tex = {"paper/sections/" + p.name: p.read_text(encoding="utf-8")
           for p in (ROOT / "paper/sections").glob("*.tex")}
    source = read_text("paper/main.tex")
    inputs = re.findall(r"\\input\{(sections/[^}]+)\}", source)
    require(sorted("paper/" + path + ".tex" for path in inputs) == sorted(tex),
            "Mismatch between manuscript inputs and sections")
    text = source + "\n" + "\n".join(tex.values())
    labels = re.findall(r"\\label\{([^}]+)\}", text)
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", text))
    require(len(labels) == len(set(labels)) and refs <= set(labels), "Label or reference mismatch")
    keys = set(re.findall(r"@\w+\{([^,]+),", read_text("paper/references.bib")))
    cites = {k.strip() for group in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", text)
             for k in group.split(",")}
    require(cites == keys, f"Citation key mismatch: {sorted(cites ^ keys)}")
    names = set()
    for row in index["overview"] + index["inline_references"]:
        name = row["declaration"]
        a, b = row["start"], row["end"]
        require(1 <= a <= b <= len(lean), f"Out-of-bounds source range for {name}")
        require(name.split(".")[-1] in "\n".join(lean[a-1:b]), f"Name missing at line {a}")
        section = tex[row["source"]]
        if "label" in row:
            require(row["conjunction"], f"Unexpected dependency flag for {name}")
            require(r"\label{" + row["label"] + "}" in section, f"Missing label for {name}")
            require(f"#L{a}-L{b}" in text and r"\nolinkurl{" + name + "}" in text,
                    f"Missing correspondence entry for {name}")
        else:
            printed = row["printed"]
            require(name == printed or name.endswith("." + printed), f"Unexpected alias for {name}")
            line = section.splitlines()[row["line"] - 1]
            require(r"\mcode{" + printed + "}" in line, f"Inline reference moved for {name}")
        names.add(name)
    require(set(index["roots"].values()) <= names, "Missing theorem in correspondence")
    print(f"Checked source references to {len(names)} declarations and {len(keys)} citations.")


def main():
    record = json.loads(read_text("audit/clean-verification.json"))
    lean = check_proof(record)
    check_index(record, lean)
    print("Integrity checks passed. See docs/REPRODUCING.md for kernel replay.")


if __name__ == "__main__":
    main()
