"""Check the saved PE experiments without running Lake or replaying proofs."""

from __future__ import annotations

from collections import Counter
import contextlib
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

import prepare

sys.path.insert(0, str(prepare.ROOT / "python"))

import score_pe  # noqa: E402
from sigaba_runtime import digest, fingerprint  # noqa: E402


def evidence(name: str) -> dict:
    return json.loads((prepare.HERE / "evidence" / (name + ".json")).read_bytes())


def source_digest(files: dict[str, bytes]) -> str:
    """The verifier's single-package source digest, including the Lake pins."""
    package = json.loads(files["lake-manifest.json"])["name"]
    return fingerprint({package: {path: digest(data) for path, data in files.items()}})


class Experiment(unittest.TestCase):
    def test_source_and_problem(self):
        reference = evidence("problem")
        self.assertEqual(reference["problem"], evidence("original-score")["problem"])
        variants = json.loads((prepare.HERE / "manifest.json").read_bytes())["variants"]
        original = prepare.sources(prepare.BASE)
        for name in variants:
            with self.subTest(variant=name):
                files = prepare.materialize(name)
                for path in set(original) | set(files):
                    if path in prepare.CONFIG or path.startswith("PE/ExpLUT/") or path == "PE/ExpLUT.lean":
                        continue
                    self.assertEqual(original[path], files[path], path)
                for entry in reference["modules"]:
                    self.assertEqual(files[entry["source"]], entry["text"].encode())
                if name != "timeline":
                    continue
                verdict = evidence(name + "-verdict")
                self.assertEqual(source_digest(files), verdict["sourceDigest"])
                for key in ("approvalDigest", "coreDigest", "leanToolchain"):
                    self.assertEqual(reference[key], verdict[key])
                self.assertEqual(verdict["problem"], reference["problem"])
                self.assertEqual(verdict["module"], "PE.ExpLUT")
                self.assertEqual(verdict["theorem"], "AdvancedCryptography.ExpLUT")
                self.assertEqual(verdict["theorem"], evidence(name + "-score")["submission"])
                self.assertEqual(verdict["verdict"], "verified")
                self.assertTrue(verdict["approvedProblemMatched"] and verdict["ledgerEligible"])
                self.assertEqual(verdict["replayedModules"], len(verdict["replayed"]))
                self.assertIn(verdict["module"], verdict["replayed"])
                self.assertLessEqual(set(verdict["axioms"]), {"propext", "Classical.choice", "Quot.sound"})
                self.assertEqual(verdict["paper"]["mode"], "equations")
                self.assertEqual([p["algorithm"] for p in verdict["paper"]["pages"]],
                                 ["setup", "enc", "keyGen", "dec", "Sim"])

    def test_archived_evidence(self):
        old, current = evidence("archive/problem"), evidence("problem")
        self.assertEqual(old["problem"].replace("AdvancedEncryption", "AdvancedCryptography"),
                         current["problem"])
        self.assertEqual(
            {m["source"]: m["text"].replace("AdvancedEncryption", "AdvancedCryptography")
             for m in old["modules"]},
            {m["source"]: m["text"] for m in current["modules"]},
        )
        for name in ("compact", "recursive", "striped", "adaptive", "timeline"):
            with self.subTest(variant=name):
                verdict = evidence("archive/" + name + "-verdict")
                for key in ("approvalDigest", "coreDigest", "leanToolchain"):
                    self.assertEqual(old[key], verdict[key])
                self.assertEqual(verdict["theorem"], evidence("archive/" + name + "-score")["submission"])
                if name == "compact":
                    self.assertEqual(verdict["verdict"], "rejected")
                    self.assertFalse(verdict["ledgerEligible"])
                else:
                    self.assertEqual(verdict["problem"], old["problem"])
                    self.assertEqual(verdict["verdict"], "verified")
                    self.assertTrue(verdict["approvedProblemMatched"] and verdict["ledgerEligible"])
        for name in ("original", "timeline"):
            archived = evidence("archive/" + name + "-score")
            native = evidence(name + "-score")
            for key in ("score", "rates", "uniqueIRCount", "uniqueIRSum"):
                self.assertEqual(archived[key], native[key], (name, key))
            # The namespace change affects some hashes. Compare every named
            # group and its cost in addition to the overall multiplicities.
            self.assertCountEqual(
                [(component["names"], component["rate"]) for component in archived["uniqueComponents"]],
                [(component["names"], component["rate"]) for component in native["uniqueComponents"]],
            )

    def test_scores(self):
        for path in sorted((prepare.HERE / "evidence").rglob("*-score.json")):
            with self.subTest(file=path.relative_to(prepare.HERE)):
                score = json.loads(path.read_bytes())
                reference = json.loads((path.parent / "problem.json").read_bytes())
                self.assertEqual(score["problem"], reference["problem"])
                self.assertEqual(score["order"], ["enc", "dec", "keyGen", "setup", "uniqueComponent"])
                self.assertEqual(score_pe.pack(score["rates"]), score["score"])
                components = score["uniqueComponents"]
                self.assertEqual(len({v["hash"] for v in components}), len(components))
                self.assertEqual(len(components), score["uniqueIRCount"])
                counts = Counter(tuple(v["rate"]) for v in components)
                self.assertEqual(score["uniqueIRSum"], [
                    {"d": d, "e": e, "count": counts[d, e]} for d, e in sorted(counts, reverse=True)
                ])
                self.assertEqual(list(max(counts)), score["rates"][-1])

    def test_worker_records_and_standalone_modules(self):
        stages = {name: prepare.materialize(name) for name in ("timeline", "streams")}
        timeline, streams = stages["timeline"], stages["streams"]
        self.assertEqual(len(streams.keys() - timeline.keys()), 18)
        self.assertTrue(all(streams[k] == data for k, data in timeline.items()))
        rounds = evidence("rounds")["rounds"]
        self.assertEqual([r["wave"] for r in rounds], list(range(21, 26)))
        for entry in rounds:
            self.assertEqual(entry["workers"], 2)
            self.assertEqual({leg["leg"] for leg in entry["legs"]}, {1, 2})
            self.assertEqual({f["slot"] for f in entry["fragments"]}, {0, 1})
            for f in entry["fragments"]:
                path = f"PE/ExpLUT/{f['module']}.lean"
                data = stages[f["checkpoint"]][path]
                self.assertEqual(hashlib.sha256(data).hexdigest(), f["checkpointSha256"])

    def test_default_uses_best_verified_variant(self):
        verified = []
        for path in (prepare.HERE / "evidence").rglob("*-verdict.json"):
            verdict = json.loads(path.read_bytes())
            if (verdict["verdict"] == "verified" and verdict["ledgerEligible"]
                    and verdict["approvedProblemMatched"]):
                name = path.name.removesuffix("-verdict.json")
                score = json.loads((path.parent / (name + "-score.json")).read_bytes())
                verified.append((score["score"], name))
        with mock.patch.object(sys, "argv", ["prepare.py", "--check"]), contextlib.redirect_stdout(io.StringIO()) as out:
            prepare.main()
        self.assertEqual(min(verified)[1], out.getvalue().split()[0])

    def test_reuse_and_preservation(self):
        with tempfile.TemporaryDirectory() as temp, mock.patch.object(prepare, "ROOT", Path(temp)):
            builds = Path(temp) / ".lake" / "pe-runs"
            with mock.patch.object(prepare, "BUILDS", builds), mock.patch.object(
                sys, "argv", ["prepare.py", "--name", "test"]
            ), contextlib.redirect_stdout(io.StringIO()):
                prepare.main()
                project = builds / "test"
                source = project / "PE" / "ExpLUT.lean"
                before = source.stat()
                cache = project / ".lake" / "build" / "index"
                cache.parent.mkdir(parents=True)
                cache.write_bytes(b"cached")
                prepare.main()
                self.assertEqual(source.stat().st_mtime_ns, before.st_mtime_ns)
                self.assertEqual(cache.read_bytes(), b"cached")
                extra = project / "Local.lean"
                extra.write_bytes(b"-- additional verifier input\n")
                with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                    prepare.main()
                self.assertEqual(extra.read_bytes(), b"-- additional verifier input\n")
                extra.unlink()
                source.write_bytes(b"-- local changes\n")
                with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                    prepare.main()
                self.assertEqual(source.read_bytes(), b"-- local changes\n")
                self.assertEqual(cache.read_bytes(), b"cached")


if __name__ == "__main__":
    unittest.main()
