#!/usr/bin/env python3
"""One-shot interface to a provisioned SigabaNeo checkout."""

from __future__ import annotations

import argparse
import contextlib
import io
import json
import math
import signal
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from sigaba_runtime import CORE, VERSION, Failure, Runtime  # noqa: E402
import sigaba_verify  # noqa: E402


class Parser(argparse.ArgumentParser):
    def error(self, message):
        raise Failure("usage", message)


def _options(parser: Parser, *, theorem: bool):
    parser.add_argument("--project", type=Path, help="Lake package root (default: nearest enclosing)")
    parser.add_argument("--module", required=True, help="declaring Lean module")
    parser.add_argument("--dependency", action="append", default=[], metavar="NAME=DIR",
                        help="allow a specific external local Lake dependency")
    parser.add_argument("--timeout", type=float, default=900, help="wall time limit in seconds")
    parser.add_argument("-j", "--jobs", type=int, default=1,
                        help="maximum concurrent isolated module builds (default: 1)")
    if theorem:
        parser.add_argument("--theorem", required=True, help="fully qualified closed submission")
        parser.add_argument("--against", type=Path, help="caller-approved external problem snapshot")
        paper = parser.add_mutually_exclusive_group()
        paper.add_argument("--write-tex", type=Path, help="write a new verified circuit document")
        paper.add_argument("--check-tex", type=Path, help="compare a circuit document byte for byte")
        parser.add_argument("--ledger", action="store_true",
                            help="check assumption hashes and premise eligibility against AssumptionLedger")
    else:
        parser.add_argument("--problem", required=True, help="fully qualified problem")
        parser.add_argument("--out", type=Path, required=True, help="new external JSON snapshot")
    parser.add_argument("--json", action="store_true", help="emit one JSON object")


def _arguments(args) -> dict:
    options = vars(args).copy()
    for key in ("command", "json"):
        options.pop(key, None)
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        raise Failure("usage", "expected a positive finite timeout")
    if args.jobs < 1:
        raise Failure("usage", "expected a positive number of jobs")
    grants = {}
    for spec in options.pop("dependency"):
        name, _, directory = spec.partition("=")
        if not name or not directory or name in grants:
            raise Failure("usage", "expected one --dependency NAME=DIR per external package")
        grants[name] = Path(directory).resolve()
    return dict(options, grants=grants)


def _dispatch(argv: list[str]) -> tuple[int, dict]:
    if argv and (argv[0] in {"orchestrator", "board", "automerge", "skills", "hook", "worker-update"}
                 or (argv[0].startswith(("--home", "--repo")) and "hook" in argv)
                 or any(a.split("=")[0] in {"--dag", "--new", "--reverify"} for a in argv)):
        raise Failure("usage", "removed command or DAG option, use sigaba verify --module M "
                      "--theorem N in a Lake project. See docs/MIGRATION.md")
    if argv and argv[0] == "graph":
        import sigaba_graph
        return sigaba_graph.dispatch(argv[1:])
    if argv and argv[0] == "ledger":
        import sigaba_ledger
        return sigaba_ledger.dispatch(argv[1:])
    parser = Parser(prog="sigaba", allow_abbrev=False,
                    description="Check closed SigabaNeo submissions in ordinary Lake projects.")
    parser.add_argument("--version", action="store_true", help="show CLI and Lean versions")
    actions = parser.add_subparsers(dest="command")
    for cmd, help_text in (("doctor", "check the local Core, toolchain, dependencies and isolation"),
                           ("version", "show CLI and Lean versions")):
        action = actions.add_parser(cmd, help=help_text, allow_abbrev=False)
        action.add_argument("--json", action="store_true")
    verify = actions.add_parser("verify", help="independently verify a named submission",
                                allow_abbrev=False)
    _options(verify, theorem=True)
    circuit = actions.add_parser("circuit", help="exact NAND counts for circuit submissions",
                                 allow_abbrev=False)
    cost = circuit.add_subparsers(dest="operation").add_parser(
        "cost", help="count NAND gates at a concrete index", allow_abbrev=False)
    cost.set_defaults(implementation=None, defer_steps=False)
    cost.add_argument("--project", type=Path)
    cost.add_argument("--module", required=True, help="Lean module declaring the submission")
    cost.add_argument("--submission", required=True, help="closed circuit submission theorem")
    cost.add_argument("--kappa", required=True, type=int)
    cost.add_argument("--timeout", type=float, default=900)
    cost.add_argument("--json", action="store_true")
    actions.add_parser("graph", help="reports, exact costs, web pages and IR diffs of implementation graphs",
                       allow_abbrev=False)
    actions.add_parser("ledger", help="audit AssumptionLedger, check append-only updates or check submission eligibility",
                       allow_abbrev=False)
    statements = actions.add_parser("statement", help="generate Lean statements or prepare a problem snapshot",
                                    description="Use snapshot to freeze a problem for review. Use submission "
                                    "with --check for independent verification. Without --check the "
                                    "statement commands emit Lean source.")
    kinds = statements.add_subparsers(dest="operation")
    for kind in ("snapshot", "submission", "bind-check", "attack", "refute-premise"):
        kinds.add_parser(kind)
    if argv == ["statement"]:
        statements.print_help()
        return 0, {}
    if argv[:2] == ["statement", "snapshot"]:
        snapshot = Parser(prog="sigaba statement snapshot", allow_abbrev=False,
                          description="Freeze a problem's imported sources for independent review.")
        _options(snapshot, theorem=False)
        return sigaba_verify.run(**_arguments(snapshot.parse_args(argv[2:])))
    if argv[:2] == ["statement", "submission"] and "--check" in argv:
        rest = [a.replace("--import", "--module", 1) if a.split("=")[0] == "--import" else a
                for a in argv[2:] if a != "--check"]
        if ("--help" not in rest and "-h" not in rest
                and sum(a.split("=")[0] == "--module" for a in rest) != 1):
            raise Failure("usage", "--check needs exactly one declaring --import or --module")
        opts = _arguments(verify.parse_args(rest))
        builtin = (opts["project"] is None and
                   opts["module"].startswith(("SigabaNeoDSL.", "SigabaNeoStd.")))
        return sigaba_verify.run(**opts, core_example=builtin)
    if argv[:1] == ["statement"] and argv[1] not in {"--help", "-h"}:
        if "--json" in argv:
            raise Failure("usage", "--json requires a check or snapshot, not source generation")
        import sigaba_statement
        try:
            return sigaba_statement.main(argv[1:]), {}
        except ValueError as e:
            raise Failure("usage", str(e)) from e
    if argv == ["--version", "--json"]:
        argv = ["version", "--json"]
    args = parser.parse_args(argv)
    if args.command == "circuit":
        if args.operation is None:
            circuit.print_help()
            return 0, {}
        import sigaba_graph
        return sigaba_graph.run_cost(args, circuit=True)
    if args.command == "verify":
        del args.version
        return sigaba_verify.run(**_arguments(args))
    if args.command == "doctor":
        runtime = Runtime()
        runtime.check_imports()
        return 0, dict(ok=True, version=VERSION, core=str(CORE), isolation="bubblewrap",
                       dependencies=len(runtime.pins), **runtime.identity)
    if args.command == "version" or args.version:
        return 0, dict(version=VERSION, leanToolchain=(CORE / "lean-toolchain").read_text().strip())
    parser.print_help()
    return 0, {}


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    as_json = "--json" in args
    try:
        if as_json:
            args = [arg for arg in args if arg != "--json"]
            if not args:
                raise Failure("usage", "expected a command, try sigaba --help")
            if "--help" not in args and "-h" not in args:
                args.append("--json")
            with contextlib.redirect_stdout(io.StringIO()) as captured:
                try:
                    status, result = _dispatch(args)
                except SystemExit as exit:
                    if exit.code:
                        raise Failure("usage", "invalid arguments") from exit
                    status, result = 0, {}
            if not result:
                result = dict(help=captured.getvalue())
        else:
            status, result = _dispatch(args)
    except Failure as e:
        status, result = e.status, dict(verdict="rejected" if e.status == 1 else "error",
                                        phase=e.phase, diagnostic=str(e))
    except KeyboardInterrupt:
        status, result = 2, dict(verdict="error", phase="interrupted", diagnostic="interrupted")
    except Exception as e:
        status, result = 2, dict(verdict="error", phase="internal",
                                 diagnostic=f"{type(e).__name__}: {e}")
    if result:
        if as_json:
            print(json.dumps(result, sort_keys=True, allow_nan=False))
        elif result.get("verdict") in {"verified", "checked_problem", "rejected", "error"}:
            # A build diagnostic can contain terminal control sequences.
            message = sigaba_verify.report(result)
            print("".join(c if c.isprintable() or c in "\n\t" else "?" for c in message),
                  file=sys.stderr if status else sys.stdout)
        elif result.get("schema") in {
            "sigaba-assumption-ledger/1",
            "sigaba-ledger-append-check/1",
            "sigaba-ledger-eligibility/1",
        } or result.get("verdict") == "ledger_snapshot":
            import sigaba_ledger
            print(sigaba_ledger.report(result), file=sys.stderr if status else sys.stdout)
        else:
            print(json.dumps(result, indent=2))
    return status


def cli() -> int:
    def interrupt(*_):
        raise KeyboardInterrupt

    signal.signal(signal.SIGTERM, interrupt)
    signal.signal(signal.SIGHUP, interrupt)
    return main()


if __name__ == "__main__":
    raise SystemExit(cli())
