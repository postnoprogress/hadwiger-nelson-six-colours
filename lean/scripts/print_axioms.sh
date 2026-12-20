#!/bin/bash
# Print the axioms the main theorems depend on. Run from the folder lean/ after `lake build`.
# Expected: the soundness theorems, the corollary and the inequality use only propext,
# Classical.choice, Quot.sound; a theorem that uses a certificate adds that certificate's one
# `native_decide` axiom (HN.Certs.<name>_check._native.native_decide.ax_1_1).
# HN.PartialColouring.colourable also lists sorryAx: it goes through the two open lemmas S1, S2
# of Statement.lean, which no main theorem uses.
cd "$(dirname "$0")/.." || exit 2
tmp=$(mktemp -d) || exit 2
trap 'rm -rf "$tmp"' EXIT
{
  echo "import HN"
  for t in HN.Certificate.check_sound HN.Certificate.check_sound_claim \
           HN.PartialColouring.colourable \
           HN.PartialColouring.colourable_of_cell HN.PartialColouring.colourable_le \
           HN.Published.pritikin_6197 HN.Published.parts_6992 HN.Published.hex7_density_zero \
           HN.Published.i2_16931_partialColouring HN.Published.i2_16931 \
           HN.Published.i2_16931_sets HN.Published.i2_16931_bound \
           HN.Main.disjoint_classes HN.Main.six_colouring_up_to_density \
           HN.Main.sixteen_thousand_lt HN.Main.unit_distance_graphs_le_16931 \
           HN.Certs.Refuse_i2_16931_shrunk_refused; do
    echo "#print axioms $t"
  done
  echo "#print HN.Certs.Cert_i2_16931_check._native.native_decide.ax_1_1"
} > "$tmp/Axioms.lean"
lake env lean "$tmp/Axioms.lean"
# the counting argument (built separately: lake build HN.Relaxed.Numbers18132); expected: only the
# three standard axioms for every theorem below (the cited bound of the conditional theorem is a hypothesis)
{
  echo "import HN.Relaxed.Numbers18132"
  for t in SimpleGraph.edge_bound_nat SimpleGraph.edge_bound_real HN.Relaxed.common_unit_le_two \
           HN.Relaxed.unit_pairs_le HN.Relaxed.exists_good HN.Relaxed.colourable_of_counting \
           HN.Relaxed.blank_prob_le HN.Relaxed.mono_prob_le HN.Relaxed.colourable_of_placement \
           HN.Relaxed.colourable_explicit_le; do
    echo "#print axioms $t"
  done
  sed -n 's/^theorem \(numbers_[0-9]*\|vertex_bound_[0-9A-Za-z_]*\).*/#print axioms HN.Relaxed.\1/p' HN/Relaxed/Numbers*.lean
} > "$tmp/AxiomsRelaxed.lean"
lake env lean "$tmp/AxiomsRelaxed.lean"
