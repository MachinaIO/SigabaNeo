"""The independent process must supply a fresh, complete, bounded result."""

import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from sigaba_runtime import Failure, read_object, read_regular  # noqa: E402
from sigaba_verify import _validate  # noqa: E402


class Evidence(unittest.TestCase):
    def test_only_bounded_regular_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            path = base / "result.json"
            self.assertIsNone(read_regular(path))
            self.assertIsNone(read_regular(base))
            target = base / "elsewhere"
            target.write_text('{"verdict":"verified"}')
            path.symlink_to(target)
            self.assertIsNone(read_regular(path))
            path.unlink()
            os.mkfifo(path)
            self.assertIsNone(read_regular(path))
            path.unlink()
            path.write_bytes(b"\xff")
            self.assertIsNone(read_regular(path))
            path.write_text('{"verdict":"rejected"}')
            self.assertIsNone(read_regular(path, limit=10))
            self.assertEqual(read_regular(path), path.read_text())
            for text in ("", "[{}]", "not JSON", '{"x":1,"x":2}', '{"x":NaN}'):
                with self.subTest(data=text), self.assertRaises(Failure) as err:
                    path.write_text(text)
                    read_object(path, "evidence")
                self.assertEqual((err.exception.phase, err.exception.status), ("evidence", 2))

    def test_response_bound_to_request(self):
        request = dict(module="Local.Solution", theorem="Local.answer", requestId="fresh",
                       scope="approved_problem", problem="Local.Task", problemModule="Local.Spec",
                       localModules=["Local.Solution", "Local.Spec", "Helper"])
        response = dict(module="Local.Solution", theorem="Local.answer", requestId="fresh",
                        scope="approved_problem", problem="Local.Task", problemModule="Local.Spec",
                        verdict="verified", axioms=["propext"], replayedModules=3,
                        paper={"mode": "trace", "pages": []},
                        replayed=["Local.Spec", "Helper", "Local.Solution"])
        self.assertEqual(_validate(response, request)["verdict"], "verified")
        for key in response:
            with self.subTest(missing=key), self.assertRaisesRegex(Failure, "invalid checker evidence"):
                _validate({k: v for k, v in response.items() if k != key}, request)
        for fields in [
            dict(requestId="previous"), dict(scope="submission"), dict(module="Local.Alias"),
            dict(theorem="Local.other"), dict(problem="Local.Other"), dict(problemModule="Reexport"),
            dict(axioms=["sorryAx"]), dict(axioms=["propext", "propext"]), dict(replayedModules=True),
            dict(replayed=["Local.Spec", "Local.Solution", "Different.Helper"]),
            dict(replayed=["Local.Spec", "Local.Solution", "Helper", "Helper"], replayedModules=4),
            dict(paper={}), dict(paper={"mode": "trace", "pages": [{}]}),
            dict(paper={"mode": "trace", "pages": [], "parameters": ["x"]}),
            dict(paper={"mode": "equations", "pages": []}),
            dict(paper={"mode": "equations", "pages": [], "parameters": [None]}),
            dict(paper={"mode": "equations", "parameters": [], "fixedSizes": [[None, "w"]], "pages": []}),
            dict(paper={"mode": "equations", "parameters": [], "fixedSizes": [],
                        "pages": [{"algorithm": "KeyGen"}]}),
            dict(verdict="rejected", phase="unknown"), dict(verdict="checked_problem"),
        ]:
            with self.subTest(fields=fields), self.assertRaises(Failure) as err:
                _validate({**response, **fields}, request)
            self.assertEqual((err.exception.phase, err.exception.status), ("evidence", 2))
        with self.assertRaises(Failure) as rejected:
            _validate(dict(response, verdict="rejected", phase="binding", diagnostic="bad owner"),
                      request)
        self.assertEqual((rejected.exception.phase, rejected.exception.status), ("binding", 1))

    def test_json_serialization_is_deterministic(self):
        from sigaba_runtime import fingerprint
        value = {"one": "κ", "two": [True, None, 3]}
        self.assertEqual(fingerprint(value), fingerprint(json.loads(json.dumps(value))))
        self.assertEqual(fingerprint(value), fingerprint(dict(reversed(list(value.items())))))
        self.assertNotEqual(fingerprint(value), fingerprint(dict(value, one="k")))
