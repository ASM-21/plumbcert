#!/usr/bin/env bash
# Full verification gate: Lean proofs, axiom audit, Python parity and property
# tests, and the JSON -> Lean -> kernel-check round trip.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "==> lake build (proofs + axiom audit)"
lake build

echo "==> grep for sorry"
if grep -rn --include='*.lean' -E '(^|[^[:alnum:]_.])sorry([^[:alnum:]_]|$)' TolStack/ TolStack.lean; then
  echo "FAIL: sorry found"; exit 1
fi
echo "    none"

echo "==> regenerate golden report from Lean"
cat > /tmp/tolstack_golden.lean <<'EOF'
import TolStack
open TolStack TolStack.Examples
def main : IO Unit := IO.print (report axialGap 250 600)
EOF
lake env lean --run /tmp/tolstack_golden.lean > /tmp/tolstack_golden.txt
if ! diff -q /tmp/tolstack_golden.txt python/tests/golden/axial_gap_report.txt >/dev/null; then
  echo "FAIL: Lean report drifted from the golden file"
  diff /tmp/tolstack_golden.txt python/tests/golden/axial_gap_report.txt || true
  exit 1
fi
echo "    golden report matches"

echo "==> regenerate golden position-fit report from Lean"
cat > /tmp/tolstack_fit_golden.lean <<'EOF2'
import TolStack
open TolStack TolStack.PositionExamples
def main : IO Unit := IO.print (Fit.report dowelFit)
EOF2
lake env lean --run /tmp/tolstack_fit_golden.lean > /tmp/tolstack_fit_golden.txt
if ! diff -q /tmp/tolstack_fit_golden.txt python/tests/golden/dowel_fit_report.txt >/dev/null; then
  echo "FAIL: Lean position-fit report drifted from the golden file"
  diff /tmp/tolstack_fit_golden.txt python/tests/golden/dowel_fit_report.txt || true
  exit 1
fi
echo "    golden position-fit report matches"

echo "==> Stage 1F loop modules current with the solver"
if [ -n "${PLUMBCERT_MUTATING:-}" ]; then
  echo "    skipped under mutation testing (the diff would kill every mutant)"
else
  python3 scripts/gen_loops.py --check
fi

echo "==> Stage 1H implicit-loop modules current with the solver"
if [ -n "${PLUMBCERT_MUTATING:-}" ]; then
  echo "    skipped under mutation testing (the diff would kill every mutant)"
else
  python3 scripts/gen_implicit.py --check
fi

echo "==> Stage 1I coupled-loop modules current with the solver"
if [ -n "${PLUMBCERT_MUTATING:-}" ]; then
  echo "    skipped under mutation testing (the diff would kill every mutant)"
else
  python3 scripts/gen_coupled.py --check
fi

echo "==> Stage 1J n-unknown loop modules current with the solver"
if [ -n "${PLUMBCERT_MUTATING:-}" ]; then
  echo "    skipped under mutation testing (the diff would kill every mutant)"
else
  python3 scripts/gen_coupledn.py --check
fi

echo "==> Stage 1K datum-frame modules current with the solver"
if [ -n "${PLUMBCERT_MUTATING:-}" ]; then
  echo "    skipped under mutation testing (the diff would kill every mutant)"
else
  python3 scripts/gen_frame.py --check
fi

echo "==> python tests"
(cd python && python3 -m unittest discover -s tests -t . -q)

echo "==> CLI on the worked example"
(cd python && python3 -m tolstack ../examples/axial_gap.json)

echo "==> CLI on the worked position fit"
(cd python && python3 -m tolstack ../examples/dowel_fit.json)

echo "==> CLI on the Stage 1D joints (floating fastener, composite frames, datum shift)"
for j in m10_float cover_composite flange_datum; do
  (cd python && python3 -m tolstack --quiet "../examples/$j.json")
done

echo "==> CLI on the Stage 1G floating pattern"
(cd python && python3 -m tolstack --quiet ../examples/cover_three_dowels.json)

echo "==> CLI on the Stage 1F vector loops (tilt post must FAIL: linearization misses it)"
for j in clutch_loop vblock_loop; do
  (cd python && python3 -m tolstack --quiet "../examples/$j.json")
done
if (cd python && python3 -m tolstack --quiet ../examples/tilt_post.json); then
  echo "FAIL: tilt_post.json should fail its window"; exit 1
fi

echo "==> CLI on the Stage 1H implicit loops (toggle must FAIL: linearization misses it)"
for j in fourbar_implicit cam_implicit; do
  (cd python && python3 -m tolstack --quiet "../examples/$j.json")
done
if (cd python && python3 -m tolstack --quiet ../examples/toggle_implicit.json); then
  echo "FAIL: toggle_implicit.json should fail its window"; exit 1
fi

echo "==> CLI on the Stage 1I coupled loop"
(cd python && python3 -m tolstack --quiet ../examples/fourbar_coupled.json)

echo "==> CLI on the Stage 1J loops with three coupled unknowns"
for j in seat_coupledn plate_coupledn; do
  (cd python && python3 -m tolstack --quiet "../examples/$j.json")
done

echo "==> CLI on the Stage 1K datum frame (bracket on a round pin and a diamond pin)"
(cd python && python3 -m tolstack --quiet ../examples/bracket_frame.json)

echo
echo "ALL CHECKS PASSED"
