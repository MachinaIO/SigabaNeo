"""The DAG's v2 verifier (`dag_verify.py`) on a small 3-kind DAG, with Lean.

1. The base's nodes are checked again (`--reverify`) and recorded: their semantic IDs, and the
   proof of `T.two_eq`, which makes it `Proved`.
2. A pull request with good and bad nodes: every status the gate reports, semantic duplicates
   (another text of a closed `Prop` definition, another name), duplicate proofs (the same text up
   to comments), the syntactic filter, sketches (`H → X`) and complete proofs (through the records).

    python3 -m unittest discover -s python/tests -p 'test_dag_verify.py' -v
"""

from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

import common  # noqa: F401  (puts python/ on the path)
import dag as D
import dag_tools as T
import dag_verify as V

ENV = {"id": "e1", "lean": "local", "core": "local", "core_url": "https://github.com/x/y",
       "image": "local", "state": "default", "std": None}


def node(kind: str, name: str, text: str, sid: str = "", proof_type: str = "prove") -> dict:
    if kind == "definition":
        p = f"dag/Definitions/Def_{name}"
        meta = {"name": name, "title": name}
    else:
        p = f"dag/Solutions/{D.slug(name)}/Sub_{sid}"
        meta = {"prop": name, "proof_type": proof_type}
    return {p + ".lean": text, p + ".json": json.dumps(meta)}


def write(root: Path, files: dict[str, str]) -> None:
    for rel, text in files.items():
        (root / rel).parent.mkdir(parents=True, exist_ok=True)
        (root / rel).write_text(text)


BASE = {
    **node("definition", "Two",
           "namespace T\n\ndef two : Nat := 2\n\ndef two_eq : Prop := two = 2\n\n"
           "def two_pos : Prop := 0 < two\n\nend T\n"),
    **node("solution", "T.two_eq", "import Definitions.Def_Two\n\ntheorem solution : T.two_eq := rfl\n", "base"),
}

PR = {
    # Good: a definition with closed Props, a sketch `T3.aux → T3.three_eq`, a proof through a
    # proved prop `T.two_eq → T.two_pos`, and a disproof `¬ T.two_three`.
    **node("definition", "Three",
           "namespace T3\n\ndef three : Nat := 3\n\ndef three_eq : Prop := three = 3\n\n"
           "def aux : Prop := three = 1 + 2\n\nend T3\n"),
    **node("solution", "T3.three_eq", "import Definitions.Def_Three\n\n"
           "theorem solution : T3.aux → T3.three_eq := id\n", "sketch"),
    **node("solution", "T.two_pos", "import Definitions.Def_Two\n\n"
           "theorem solution : T.two_eq → T.two_pos := by intro h; dsimp [T.two_pos]; rw [h]; decide\n", "full"),
    **node("definition", "TwoThree",
           "import Definitions.Def_Two\n\ndef T.two_three : Prop := T.two = 3\n"),
    **node("solution", "T.two_three", "import Definitions.Def_Two\nimport Definitions.Def_TwoThree\n\n"
           "theorem solution : ¬ T.two_three := by intro h; cases h\n", "no", "disprove"),
    # Semantic duplicate Prop: T.two_eq again under another name.
    **node("definition", "TwoEqAgain",
           "import Definitions.Def_Two\n\ndef T.two_eq_again : Prop := T.two = (2 : Nat)\n"),
    # A duplicate proof: the base's, with a comment.
    **node("solution", "T.two_eq", "import Definitions.Def_Two\n-- again\n\n"
           "theorem solution : T.two_eq := rfl\n", "again"),
    # The same proof twice in one pull request (another id, a comment): the second is a duplicate.
    **node("solution", "T.two_pos", "import Definitions.Def_Two\n\n"
           "-- again\ntheorem solution : T.two_eq → T.two_pos := by intro h; dsimp [T.two_pos]; rw [h]; decide\n", "full2"),
    # Bad solutions.
    **node("solution", "T.two_eq", "import Definitions.Def_Two\n\ntheorem solution : T.two_eq := rfl rfl\n", "ce"),
    **node("solution", "T.two_eq", "import Definitions.Def_Two\n\ntheorem solution : True := trivial\n", "wa"),
    **node("solution", "T.two_eq", "import Definitions.Def_Two\n\ntheorem solution : T.two_eq := sorry\n", "sorry"),
    **node("solution", "T.two_eq", "import Definitions.Def_Two\n\naxiom cheat : T.two_eq\n\n"
           "theorem solution : T.two_eq := cheat\n", "axiom"),
    **node("solution", "T.two_eq", "import Definitions.Def_Two\n\n#eval (2 : Nat)\n\n"
           "theorem solution : T.two_eq := rfl\n", "eval"),
    **node("solution", "T.two_eq", "import Definitions.Def_Two\nimport Lean\n\n"
           "set_option debug.skipKernelTC true in\ntheorem solution : T.two_eq := rfl\n", "skip"),
    **node("solution", "T.two_eq", "import Definitions.Def_Two\nimport SigabaNeo.Platform\n\n"
           "theorem solution : T.two_eq := rfl\n", "platform"),
    **node("solution", "T.two_pos", "import Definitions.Def_Two\n\n"
           "theorem solution : T.two_pos → T.two_pos := id\n", "self"),
    # Recursion and inductive types vs forbidden partial/unsafe/implemented_by/sorry.
    **node("definition", "Rec", "inductive Tree | leaf | node (l r : Tree)\n\n"
           "def Tree.size : Tree → Nat\n  | .leaf => 1\n  | .node l r => l.size + r.size + 1\n\n"
           "def halve : Nat → Nat\n  | 0 => 0\n  | n+1 => halve ((n+1) / 2) + 1\ndecreasing_by omega\n\n"
           "class inductive Two | a | b\n"),
    **node("definition", "Partial", "partial def loop (n : Nat) : Nat := loop n\n"),
    **node("definition", "ImplBy", "def impl (n : Nat) : Nat := n\n\n"
           "@[implemented_by impl] def f (n : Nat) : Nat := 0\n"),
    **node("definition", "FakeRec", "def g (n : Nat) : Nat := n\n\n"
           "unsafe def g._unsafe_rec (n : Nat) : Nat := 0\n"),
    **node("definition", "FakeCtorIdx", "inductive P : Prop | a | b\n\n"
           "unsafe def P.ctorIdx._impl : P → Nat := fun _ => 0\n\n"
           "@[implemented_by P.ctorIdx._impl] def P.ctorIdx : P → Nat := fun _ => 0\n"),
    **node("definition", "Sorry", "def sorryNat : Nat := sorry\n"),
}

EXPECTED = {
    "dag/Definitions/Def_Three.lean": "OK",
    "dag/Solutions/T3_three_eq/Sub_sketch.lean": "SKETCH_ACCEPTED",
    "dag/Solutions/T_two_pos/Sub_full.lean": "ACCEPTED",
    "dag/Solutions/T_two_pos/Sub_full2.lean": "DUPLICATE",
    "dag/Definitions/Def_TwoThree.lean": "OK",
    "dag/Solutions/T_two_three/Sub_no.lean": "ACCEPTED",
    "dag/Definitions/Def_TwoEqAgain.lean": "DUPLICATE",
    "dag/Solutions/T_two_eq/Sub_again.lean": "DUPLICATE",
    "dag/Solutions/T_two_eq/Sub_ce.lean": "CE",
    "dag/Solutions/T_two_eq/Sub_wa.lean": "WA",
    "dag/Solutions/T_two_eq/Sub_sorry.lean": "SORRY",
    "dag/Solutions/T_two_eq/Sub_axiom.lean": "FAILED",
    "dag/Solutions/T_two_eq/Sub_eval.lean": "LINT",
    "dag/Solutions/T_two_eq/Sub_skip.lean": "LINT",
    "dag/Solutions/T_two_eq/Sub_platform.lean": "FAILED",
    "dag/Solutions/T_two_pos/Sub_self.lean": "WA",
    "dag/Definitions/Def_Rec.lean": "OK",
    "dag/Definitions/Def_Partial.lean": "LINT",
    "dag/Definitions/Def_ImplBy.lean": "LINT",
    "dag/Definitions/Def_FakeRec.lean": "LINT",
    "dag/Definitions/Def_FakeCtorIdx.lean": "LINT",
    "dag/Definitions/Def_Sorry.lean": "FAILED",
}

state: dict = {}


def setUpModule():
    tmp = Path(tempfile.mkdtemp(prefix="sigaba-neo-verify-"))
    base = tmp / "base"
    write(base, BASE)
    write(base, {"env/environments.json": json.dumps({"environments": [ENV]})})
    # 1. The base, checked again and recorded.
    plan = sorted(p for p in BASE if p.endswith(".lean"))
    again = V.verify(base, None, "e1", None, tmp / "w0", reverify=plan)
    T.append_records(again, tmp / "records", {"author": "test"}, "e1")
    # 2. The pull request.
    write(tmp / "new", PR)
    out = V.verify(base, tmp / "new", "e1", tmp / "records", tmp / "w1", revision="f" * 40)
    state.update(tmp=tmp, base=base, again=again, out=out)


def tearDownModule():
    shutil.rmtree(state["tmp"], ignore_errors=True)


class VerifyTest(unittest.TestCase):
    def test_reverify(self):
        r = state["again"]
        self.assertTrue(r["ok"], json.dumps(r, indent=1))
        self.assertEqual({i["path"]: i["status"] for i in r["items"]}, {
            "dag/Definitions/Def_Two.lean": "OK",
            "dag/Solutions/T_two_eq/Sub_base.lean": "ACCEPTED"})
        self.assertTrue(all(i.get("id") for i in r["items"] if i["kind"] != "solution"))

    def test_statuses(self):
        r = state["out"]
        got = {i["path"]: i["status"] for i in r["items"]}
        detail = json.dumps(r, indent=1)
        self.assertEqual(got, EXPECTED, detail)
        self.assertFalse(r["ok"])
        self.assertEqual(T.check_result.__name__, "check_result")
        self.assertEqual(D.validate(r, D.schema("result")), [])

    def test_details(self):
        items = {i["path"]: i for i in state["out"]["items"]}
        self.assertEqual(items["dag/Definitions/Def_TwoEqAgain.lean"]["duplicate_of"],
                         "dag/Definitions/Def_Two.lean::T.two_eq")
        self.assertEqual(items["dag/Solutions/T_two_eq/Sub_again.lean"]["duplicate_of"],
                         "dag/Solutions/T_two_eq/Sub_base.lean")
        self.assertEqual(state["out"]["revision"], "f" * 40)
        self.assertEqual(items["dag/Solutions/T_two_pos/Sub_full2.lean"]["duplicate_of"],
                         "dag/Solutions/T_two_pos/Sub_full.lean")
        self.assertEqual(items["dag/Solutions/T3_three_eq/Sub_sketch.lean"]["uses"], ["T3.aux"])
        self.assertEqual(items["dag/Solutions/T_two_pos/Sub_full.lean"]["uses"], ["T.two_eq"])
        self.assertIn("#eval", items["dag/Solutions/T_two_eq/Sub_eval.lean"]["message"])
        self.assertIn("debug.skipKernelTC", items["dag/Solutions/T_two_eq/Sub_skip.lean"]["message"])
        self.assertIn("SigabaNeo.Platform", items["dag/Solutions/T_two_eq/Sub_platform.lean"]["message"])
        self.assertIn("its own target", items["dag/Solutions/T_two_pos/Sub_self.lean"]["message"])
        for name, why in [("Partial", "`partial`"), ("ImplBy", "`implemented_by`"),
                          ("FakeRec", "`unsafe`"), ("FakeCtorIdx", "`unsafe`")]:
            self.assertIn(why, items[f"dag/Definitions/Def_{name}.lean"]["message"])

    def test_decision(self):
        pre = {"ok": True, "accepted": True, "automerge": True, "problems": [], "added": sorted(PR)}
        d = T.decide(pre, state["out"], "alice", "pull_request_target", "e1", "f" * 40, 1)
        self.assertEqual(d["conclusion"], "failure")
        self.assertIn("`LINT`", d["comment"])


class TamperTest(unittest.TestCase):
    def test_changed_outputs_fail(self):
        """A step that changes the build outputs of another node fails its item."""
        tmp = state["tmp"]
        write(tmp / "new-tamper", node("solution", "T.two_eq", "import Definitions.Def_Two\n\n"
                                       "theorem solution : T.two_eq := by rfl\n", "t"))
        orig = V.Workspace.build

        def tampering(ws, modules):
            r = orig(ws, modules)
            if any(m.startswith("Solutions.") for m in modules):
                olean = ws.dir / ".lake/build/lib/lean/Definitions/Def_Two.olean"
                olean.write_bytes(olean.read_bytes() + b"x")
            return r

        V.Workspace.build = tampering
        try:
            out = V.verify(state["base"], tmp / "new-tamper", "e1", None, tmp / "w2", timeout=600)
        finally:
            V.Workspace.build = orig
        (item,) = out["items"]
        self.assertEqual(item["status"], "FAILED", item)
        self.assertIn("changed the build outputs", item["message"])
        self.assertFalse(out["ok"])


if __name__ == "__main__":
    unittest.main()
