"""Give the pinned upstream proofs a separate Lean 4.36 source tree."""

from pathlib import Path

ROOT = Path(__file__).resolve().parent
SRC = ROOT.parent / "lachesis_verify/upstream/Lachesis/Proofs"
DEST = ROOT / ".lake/ported/Proofs"

# The strong induction eliminator's only case is now named ind.
# A predicate passed as a set now needs an explicit set comprehension.
RENAME = {
    "Kit/Annot.lean": ("  | h n ih =>", "  | ind n ih =>"),
    "Exist/Objects.lean": ("  | h n ih =>", "  | ind n ih =>"),
    "Kit/FaultSharing.lean": ("ha.scPerLoc S (", "ha.scPerLoc {x | S x} ("),
    "Exist/History.lean": ("Snapshot H σ (Set.range f)", "Snapshot H σ (fun x => x ∈ Set.range f)"),
}

# Reuse the location and footprint lemmas on an explicit decoded program.
# Only their visibility changes. Each statement and proof stays upstream's.
EXPORT = {"Exist/Decoded.lean": ("data", "widths", "allocator", "round", "words")}


def prepare():
    for package in ("Kit", "Exist"):
        for path in sorted((SRC / package).rglob("*.lean")):
            name = path.relative_to(SRC).as_posix()
            target = DEST / name
            text = path.read_text()
            if name in RENAME:
                old, new = RENAME[name]
                if text.count(old) != 1:
                    raise ValueError(f"Unexpected Lachesis version in {name}")
                text = text.replace(old, new)
            for lemma in EXPORT.get(name, ()):
                decl = f"private theorem {lemma} "
                if text.count(decl) != 1:
                    raise ValueError(f"Missing lemma {lemma} in {name}")
                text = text.replace(decl, f"theorem {lemma} ")
            if not target.exists() or target.read_text() != text:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text)
    for name in RENAME.keys() | EXPORT.keys():
        if not (SRC / name).is_file():
            raise FileNotFoundError(f"Missing pinned Lachesis source {name}")


if __name__ == "__main__":
    prepare()
