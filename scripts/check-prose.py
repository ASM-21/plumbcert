#!/usr/bin/env python3
"""Guard the prose the way the code is guarded.

Every figure quoted in a README or doc that also appears in a tool's output is
recomputed here from the tools themselves. If prose and output drift apart, this
fails. It also fails when a required caveat has been deleted, and when an
overclaiming phrase appears outside a scoped blockquote.

    python3 scripts/check-prose.py           # run all checks
    python3 scripts/check-prose.py --inject  # self-test: prove each guard fires

The --inject mode exists because a guard that has never fired is an assumption,
not a guard.
"""
from __future__ import annotations
import argparse, re, subprocess, sys, os
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
env = dict(os.environ)


def tool_output(project: str, module: str, args: list[str]) -> str:
    r = subprocess.run([sys.executable, "-m", module] + args,
                       cwd=ROOT / project / "python", capture_output=True,
                       text=True, env=env)
    return r.stdout


# (label, project, module, args, [(regex over output, list of files that must contain the captured value)])
NUMERIC_CHECKS = [
    ("gridcert A-D contingency flow", "gridcert", "gridcert",
     ["../examples/study.json"],
     [(r"A-D with A-B out: \[([-\d.]+), ([-\d.]+)\] MW", ["README.md", "gridcert/README.md"])]),
    ("carbonsched industrial batch cost", "carbonsched", "carbonsched",
     ["../examples/scenarios.json"],
     [(r"industrial batch: (\d+) over slots", ["carbonsched/README.md"])]),
    ("tolstack axial gap limits", "tolstack", "tolstack",
     ["../examples/axial_gap.json"],
     [(r"worst-case     : \[([\d.]+), ([\d.]+)\]", ["tolstack/README.md"])]),
    ("tolstack dowel fit virtual condition", "tolstack", "tolstack",
     ["../examples/dowel_fit.json"],
     [(r"plate A dowel: .* VC ([\d.]+)", ["tolstack/README.md"])]),
    ("tolstack floating fastener virtual condition", "tolstack", "tolstack",
     ["../examples/m10_float.json"],
     [(r"plate A M10 clearance hole: .* VC ([\d.]+)", ["tolstack/README.md", "tolstack/TUTORIAL.md"])]),
    ("tolstack composite upper-segment margin", "tolstack", "tolstack",
     ["../examples/cover_composite.json"],
     [(r"upper-segment margins\s+: (-[\d.]+),", ["tolstack/TUTORIAL.md"])]),
    ("tolstack datum joint pattern-fit margin", "tolstack", "tolstack",
     ["../examples/flange_datum.json"],
     [(r"pattern fit VC margin\s+: (-[\d.]+)", ["tolstack/TUTORIAL.md"]),
      (r"datum fit MMB clearance : ([\d.]+)", ["tolstack/TUTORIAL.md"])]),
    ("tolstack tilted post certified band and linearized low", "tolstack", "tolstack",
     ["../examples/tilt_post.json"],
     [(r"certified     : \[([\d.]+) mm, ([\d.]+) mm\]", ["tolstack/README.md"]),
      (r"linearized    : \[([\d.]+) mm", ["tolstack/README.md"]),
      (r"low build     : .* -> ([\d.]+) mm", ["tolstack/README.md"])]),
    ("tolstack four-bar toggle certified band and linearized top", "tolstack", "tolstack",
     ["../examples/toggle_implicit.json"],
     [(r"certified     : \[([\d.]+) deg, ([\d.]+) deg\]", ["tolstack/README.md"]),
      (r"high build above ([\d.]+) deg", ["tolstack/README.md", "docs/FINDINGS.md"]),
      (r"linearized    : \[[\d.]+ deg, ([\d.]+) deg\]", ["tolstack/README.md", "docs/FINDINGS.md"])]),
    ("tolstack four-bar certified band", "tolstack", "tolstack",
     ["../examples/fourbar_implicit.json"],
     [(r"certified     : \[([\d.]+) deg, ([\d.]+) deg\]", ["tolstack/README.md"])]),
    ("tolstack coupled four-bar certified bands", "tolstack", "tolstack",
     ["../examples/fourbar_coupled.json"],
     [(r"coupler angle : branch .*\n    certified   : \[([\d.]+) deg, ([\d.]+) deg\]", ["tolstack/README.md"]),
      (r"rocker angle  : branch .*\n    certified   : \[([\d.]+) deg, ([\d.]+) deg\]", ["tolstack/README.md"])]),
    ("tolstack seated ball certified bands", "tolstack", "tolstack",
     ["../examples/seat_coupledn.json"],
     [(r"centre x\s+: branch .*\n    certified     : \[([-\d.]+) mm, ([-\d.]+) mm\]", ["tolstack/README.md"]),
      (r"centre y\s+: branch .*\n    certified     : \[([-\d.]+) mm, ([-\d.]+) mm\]", ["tolstack/README.md"]),
      (r"centre height\s+: branch .*\n    certified     : \[([\d.]+) mm, ([\d.]+) mm\]", ["tolstack/README.md"])]),
    ("tolstack 3-2-1 plate certified bands", "tolstack", "tolstack",
     ["../examples/plate_coupledn.json"],
     [(r"corner x\s+: branch .*\n    certified     : \[([-\d.]+) mm, ([-\d.]+) mm\]", ["tolstack/README.md"]),
      (r"corner y\s+: branch .*\n    certified     : \[([-\d.]+) mm, ([-\d.]+) mm\]", ["tolstack/README.md"]),
      (r"rotation\s+: branch .*\n    certified     : \[([-\d.]+) deg, ([-\d.]+) deg\]", ["tolstack/README.md", "docs/STATUS.md"])]),
    ("tolstack datum-frame bracket shifts and stud verdicts", "tolstack", "tolstack",
     ["../examples/bracket_frame.json"],
     [(r"hole 1 at .*\n    frame shift   : under ([\d.]+) um \(diametral\), attained above ([\d.]+) um",
       ["tolstack/README.md"]),
      (r"hole 2 at .*\n    frame shift   : under ([\d.]+) um \(diametral\), attained above ([\d.]+) um",
       ["tolstack/README.md", "docs/STATUS.md"]),
      (r"hole 2 at .*\n(?:.*\n){3}    linear add    : ([\d.]+) um", ["tolstack/README.md"]),
      (r"B-only shift  : ([\d.]+) um", ["tolstack/README.md"]),
      (r"VC ([\d.]+)\n", ["tolstack/README.md"]),
      (r"stud ([\d.]+) at basic: PASS", ["tolstack/README.md", "docs/STATUS.md"]),
      (r"stud ([\d.]+) at basic: FAIL", ["tolstack/README.md", "docs/STATUS.md"])]),
    ("tolstack three-dowel cover margins and verdicts", "tolstack", "tolstack",
     ["../examples/cover_three_dowels.json"],
     [(r"dowel 1\s+: .* margin (-[\d.]+)", ["tolstack/README.md"]),
      (r"least pair sum : ([\d.]+)", ["tolstack/README.md"])]),
    ("tolstack V-block certified band", "tolstack", "tolstack",
     ["../examples/vblock_loop.json"],
     [(r"certified     : \[([\d.]+) mm, ([\d.]+) mm\]", ["tolstack/TUTORIAL.md"]),
      (r"linearized    : \[[\d.]+ mm, ([\d.]+) mm\]", ["tolstack/TUTORIAL.md"])]),
]

# The template must stay runnable: it is the documented on-ramp for a stranger
# testing the headline tool on their own network.
def check_theorem_count() -> list[str]:
    """The headline count in STATUS.md, and each project README's own count,
    must match what stats.sh computes.

    The per-project check was added after dimcert's README was found saying 72
    theorems and 120 definitions while stats.sh counted 84 and 123, and
    carbonsched's saying 30 theorems against 34: only the STATUS.md total was
    guarded, so per-project counts drifted silently as stages landed.
    """
    r = subprocess.run(["./scripts/stats.sh"], cwd=ROOT, capture_output=True, text=True)
    m = re.search(r"TOTAL\s+(\d+)", r.stdout)
    if not m:
        return ["scripts/stats.sh produced no TOTAL line; this guard is stale"]
    total = m.group(1)
    bad = []
    text = (ROOT / "docs" / "STATUS.md").read_text()
    if f"{total} theorems" not in text:
        bad.append(f"docs/STATUS.md does not state the computed theorem count {total}")
    rows = re.findall(r"^(\w+)\s+(\d+)\s+(\d+)\s+\d+\s+\d+$", r.stdout, re.M)
    if not rows:
        return bad + ["scripts/stats.sh produced no project rows; this guard is stale"]
    for project, thms, defs in rows:
        readme = ROOT / project / "README.md"
        if not readme.exists():
            continue
        body = _flat(readme.read_text())
        if f"{thms} theorems" not in body:
            bad.append(f"{project}/README.md does not state the computed theorem count {thms}")
        for t, d in re.findall(r"(\d+) theorems, (\d+) definitions", body):
            if (t, d) != (thms, defs):
                bad.append(f"{project}/README.md says {t} theorems, {d} definitions; "
                           f"stats.sh counts {thms} and {defs}")
    return bad


def check_template() -> list[str]:
    import json, tempfile
    bad = []
    out = tool_output("gridcert", "gridcert", ["--template", "-"])
    try:
        data = json.loads(out)
    except Exception as e:
        return [f"gridcert --template did not emit valid JSON: {e}"]
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
        json.dump(data, fh)
        path = fh.name
    run = tool_output("gridcert", "gridcert", [path])
    if "base case" not in run:
        bad.append("the emitted template does not run: "
                   f"`python3 -m gridcert <template>` produced {run[:120]!r}")
    return bad


# Caveats that must not be deleted. (file, substring, why)
REQUIRED_CAVEATS = [
    ("README.md", "independent personal project",
     "employer independence statement"),
    ("README.md", "independent personal work, done on my own time",
     "employer independence statement"),
    ("README.md", "not connected to",
     "employer independence statement"),
    ("README.md", "uses no employer data, information or resources",
     "employer independence statement"),
    ("README.md", "DC screen is a screen, not an AC study",
     "the modelling-gap caveat for gridcert"),
    ("README.md", "does not guarantee the definitions model",
     "the definitions-vs-reality caveat"),
    ("docs/RELATED-WORK.md", "measured demonstration of a known technique",
     "the reframed novelty claim"),
    ("dimcert/README.md", "already done",
     "dimcert's re-instantiation status"),
    ("lyapcert/README.md", "standard practice",
     "lyapcert's re-instantiation status"),
    ("carbonsched/README.md", "El-Yaniv",
     "attribution of the competitive ratio to one-way trading"),
    ("tolstack/README.md", "known in the tolerance literature",
     "RSS non-conservativeness is not a new result"),
    ("tolstack/README.md", "One cross-section perpendicular to the axes",
     "the single-section scope of the position-tolerance model"),
    ("tolstack/README.md", "sufficient but not necessary",
     "the per-hole floating-fastener rule is not exact"),
    ("tolstack/README.md", "Placements are translation only in this stage",
     "floating parts never rotate in the Stage 1D model"),
    ("tolstack/README.md", "the Stage 1D any-size checks remain\nsufficient conditions",
     "rotation exactness is claimed for two features only"),
    ("tolstack/README.md", "The any-size pattern\nresults are sufficient only",
     "exactness is claimed for two features, not for larger patterns"),
    ("tolstack/TUTORIAL.md", "rotation is\ncovered exactly only for two features",
     "the tutorial states the scope of the rotation results"),
    ("tolstack/README.md", "the one step in this stage Lean does not check",
     "the angle-to-tangent rounding is done in Python, not Lean"),
    ("tolstack/README.md", "That\nargument is on paper only",
     "the any-size pattern result is not claimed under rotation"),
    ("tolstack/README.md", "Sound, not complete",
     "the interval splitter is not claimed complete"),
    ("tolstack/README.md", "the Poincaré–Miranda theorem is still a paper step",
     "Stage 1J existence is not claimed as checked in Lean"),
    ("tolstack/README.md", "the uniqueness test is sufficient, not\nnecessary",
     "Stage 1J's dominance test is not claimed complete"),
    ("tolstack/README.md", "linearization error grows with\nnonlinearity is known",
     "the linearization finding is not claimed as new"),
]

# Phrases that overclaim. Allowed only inside a blockquote (scoped attribution).
OVERCLAIM = [
    r"\bnovel method\b", r"\bfirst ever\b", r"\bbreakthrough\b",
    r"\bproves? (?:that )?(?:the )?(?:grid|plant|network) is safe\b",
    r"\bguarantees? correctness of the (?:model|design)\b",
    r"\bregulator[a-z]* (?:approved|accepted)\b",
]


def docs() -> list[Path]:
    out = [ROOT / "README.md"] + sorted((ROOT / "docs").glob("*.md"))
    out += [ROOT / p / "README.md" for p in
            ("tolstack", "dimcert", "lyapcert", "carbonsched", "gridcert")]
    out += [ROOT / "tolstack" / "TUTORIAL.md"]
    return [p for p in out if p.exists()]


def check_numbers() -> list[str]:
    bad = []
    for label, project, module, args, rules in NUMERIC_CHECKS:
        out = tool_output(project, module, args)
        for pattern, files in rules:
            m = re.search(pattern, out)
            if not m:
                bad.append(f"{label}: pattern {pattern!r} not found in tool output; "
                           f"the tool's format changed and this guard is stale")
                continue
            for value in m.groups():
                for f in files:
                    text = (ROOT / f).read_text()
                    if value not in text:
                        bad.append(f"{label}: computed {value} is absent from {f} "
                                   f"(prose has drifted from the tool)")
    return bad


def _flat(text: str) -> str:
    """Collapse whitespace so a caveat still counts when line-wrapped, and strip
    markdown emphasis so bolding a phrase does not delete the guard."""
    return re.sub(r"\s+", " ", text.replace("*", "").replace("`", ""))


def check_caveats() -> list[str]:
    bad = []
    for f, needle, why in REQUIRED_CAVEATS:
        p = ROOT / f
        if not p.exists():
            bad.append(f"{f} is missing entirely ({why})")
        elif _flat(needle) not in _flat(p.read_text()):
            bad.append(f"{f} no longer contains {needle!r} -- {why} was removed")
    return bad


def check_overclaim() -> list[str]:
    bad = []
    for p in docs():
        for i, line in enumerate(p.read_text().splitlines(), 1):
            if line.lstrip().startswith(">"):
                continue
            for pat in OVERCLAIM:
                if re.search(pat, line, re.I):
                    bad.append(f"{p.relative_to(ROOT)}:{i} overclaiming phrase "
                               f"matching {pat!r}: {line.strip()[:70]}")
    return bad


GUARDS = [("numeric drift", check_numbers),
          ("template runs", check_template),
          ("theorem count", check_theorem_count),
          ("required caveats", check_caveats),
          ("overclaiming", check_overclaim)]


def run() -> int:
    failures = []
    for name, fn in GUARDS:
        problems = fn()
        print(f"{'FAIL' if problems else 'ok  '}  {name}")
        for p in problems:
            print(f"        {p}")
        failures += problems
    if failures:
        print(f"\n{len(failures)} prose guard failure(s)")
        return 1
    print("\nprose matches the tools, caveats intact, no overclaiming")
    return 0


def inject() -> int:
    """Prove each guard fires by introducing the failure it claims to catch."""
    print("guard self-test: each guard must fail when its failure is injected\n")
    ok = True

    # 1. numeric drift
    p = ROOT / "gridcert" / "README.md"; orig = p.read_text()
    try:
        p.write_text(orig.replace("558.0", "999.9"))
        fired = bool(check_numbers())
        print(f"{'ok  ' if fired else 'FAIL'}  numeric drift guard fires on a changed figure")
        ok &= fired
    finally:
        p.write_text(orig)

    # 2. caveat deletion
    p = ROOT / "README.md"; orig = p.read_text()
    try:
        p.write_text(orig.replace("independent personal project", "REMOVED"))
        fired = bool(check_caveats())
        print(f"{'ok  ' if fired else 'FAIL'}  caveat guard fires when independence statement is deleted")
        ok &= fired
    finally:
        p.write_text(orig)

    # 3. per-project theorem count
    p = ROOT / "dimcert" / "README.md"; orig = p.read_text()
    try:
        p.write_text(re.sub(r"\d+ theorems, \d+ definitions", "1 theorems, 1 definitions", orig))
        fired = bool(check_theorem_count())
        print(f"{'ok  ' if fired else 'FAIL'}  theorem count guard fires on a stale project README count")
        ok &= fired
    finally:
        p.write_text(orig)

    # 4. overclaiming
    p = ROOT / "docs" / "RELATED-WORK.md"; orig = p.read_text()
    try:
        p.write_text(orig + "\nThis is a breakthrough.\n")
        fired = bool(check_overclaim())
        print(f"{'ok  ' if fired else 'FAIL'}  overclaim guard fires on an unscoped claim")
        ok &= fired
    finally:
        p.write_text(orig)

    print("\nall guards fire" if ok else "\nA GUARD DID NOT FIRE: it is an assumption, not a guard")
    return 0 if ok else 1


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--inject", action="store_true")
    a = ap.parse_args()
    sys.exit(inject() if a.inject else run())
