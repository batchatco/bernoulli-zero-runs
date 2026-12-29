#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
source scripts/env.sh
test "$(git -C "$MATHLIB_PACKAGES_DIR/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lean --version
(cd "$ROOT/lean" && sha256sum -c SHA256SUMS)
compile_sequence () {
  for name in "$@"; do
    echo "Compiling $name"
    compile_module "$name" || return 1
  done
}
compile_sequence Eulerian Simultaneous & pid1=$!
compile_sequence BernoulliHankel
compile_sequence MomentIdentity EulerSeed EulerGrid Graded MainBounds & pid2=$!
compile_sequence TerminalDefs TerminalModel
compile_sequence TerminalVertical TerminalLift TerminalMatrix TerminalRank TerminalExtension & pid3=$!
compile_sequence TerminalSites TerminalTriangle TerminalProduct TerminalLocal & pid4=$!
compile_sequence BernoulliSeed GridStep
compile_sequence GridFactors GridDegree GridSplit GridLocal GridCompare Strengthened & pid5=$!
compile_sequence TerminalArithmetic TerminalMoments TerminalLine TerminalReverse TerminalSymmetry
wait "$pid4"
compile_sequence TerminalSeries TerminalTop TerminalBoundary
wait "$pid3"; wait "$pid5"
compile_sequence TerminalTheorem
wait "$pid1"; wait "$pid2"
compile_sequence Appell DepthTwoGrid
lean "${flags[@]}" AxiomAudit.lean
