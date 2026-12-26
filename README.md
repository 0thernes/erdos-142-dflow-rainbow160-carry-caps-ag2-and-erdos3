# Wave-9 Five-Pillar Erdős #142 / #3 / #160 Zero-Mathlib Lean 4.36.0 Suite

**Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`)  
**Affiliation:** Independent Researcher, Spokane, Washington, USA  
**Contact:** `0_0@0thernes.art` · https://0thernes.art · https://github.com/0thernes  
**License:** Apache-2.0 · **Lean Toolchain:** `leanprover/lean4:v4.36.0` (Zero Mathlib)

---

## Executive Summary & Honest Epistemic Scope

This self-contained, zero-Mathlib Lean 4.36.0 repository (`autoImplicit = false`, `warningAsError = true`) proves **five coordinated pillars** in additive combinatorics and finite affine geometry connected to Erdős Problems #142, #3, and #160 — verified both by the Lean 4.36.0 kernel, by `leanchecker --fresh`, and by an independent AST-audited zero-float exact-rational Python oracle:

1. **Pillar 1 — Universal All-$k$ D-Flow Equivalence, Karp Potential Duality, Orbit-Direction Sparsity Gate & 10 Exact $\beta_k(D)$ Crowns (`Wave9Suite/AllKDFlowDuality.lean`):**
   - Proves the universal periodic-vs-interval sandwich $\beta_k(D_N) \le r_k(N)/N \le (1 + (k-1)D_N/N)\beta_k(D_N) < 2\,\beta_k(D_N)$ for all $k \ge 2$ (`all_k_dflow_lower_sandwich`, `all_k_dflow_upper_lift`).
   - Proves universal all-$k$ Karp rational potential duality (`dflow_potential_dual_upper`) over $(k-1)D$-bit shift histories and the universal all-$k$ orbit-direction sparsity gate (`all_k_orbit_direction_gate`).
   - Certifies **10 exact primal = dual $\beta_k(D)$ values** with zero `native_decide` and zero `Classical.choice`:
     $\beta_3(1)=2/3$, $\beta_3(2)=2/3$, $\beta_3(3)=1/2$, $\beta_3(4)=4/9$, $\beta_3(5)=4/9$,
     $\beta_4(1)=3/4$, $\beta_4(2)=2/3$, $\beta_4(3)=2/3$, $\beta_5(1)=4/5$, $\beta_5(2)=4/5$.
2. **Pillar 2 — Universal Van der Waerden / Chromatic Duality & Sharp Erdős #160 Bridges (`Wave9Suite/ChromaticAndRainbow160.lean`):**
   - Exact Van der Waerden / chromatic inversion duality (`vdw_chromatic_iff`) and all-$k$ pigeonhole (`chromatic_pigeonhole_all_k`).
   - Sharp factor-2 pair-packing for all $(k,3)$-rainbow colorings (`erdos160_pair_packing_sharp`: $2N \le c \cdot r_k(N)$).
   - Color-class D-Flow safety (`erdos160_color_class_dflow_safe`: zero 3-APs of step $1 \le d \le N/4$), general all-$k$ prefix reduction (`erdos160_general_k_prefix_free`), sharp $2/3$-prefix and full-interval Erdős #160 $\to r_3$ bridges (`erdos160_to_r3_prefix_bridge`, `erdos160_to_r3_full_cover_bridge`), and exact factor-1 cyclic bridge (`erdos160_cyclic_r3_bound`).
3. **Pillar 3 — Signed-Carry Transducers, Even-Base 2-Phase Parity Firewalls, Correlated Cap Graphs & Target #11 (`Wave9Suite/CarryHypergraphAndCorrelatedCaps.lean`):**
   - Exact base-$B$ signed-carry transducer biconditional (`carry_automaton_3ap_iff`) over carries $c_i \in \{-1, 0, +1\}$.
   - Universal even-base 2-phase parity firewall (`parity_firewall_2phase_sound`), instantiated on Base-6 ($8^n$ vs. $4^n$ rectangular no-carry, `base6_2phase_sound`) and Base-14 ($24^n$, `base14_2phase_sound`).
   - Complete Base-4 size-3 rectangular carry-contamination theorem (`base4_size3_all_carry_contaminated`), universal $K$-state transfer-matrix Perron lower bound (`correlated_cap_graph_lower_bound`), and Target #11 4-word-rectangle non-sufficiency counterexample (`rect_free_not_3ap_free`).
4. **Pillar 4 — Universal All-Prime $\mathrm{AG}(2, p)$ Arc Equivalence, $r_3(\mathbb{F}_5^2) = 6$, and Complete Pure-Kernel $r_5(\mathbb{F}_7^2) = 22$ (`Wave9Suite/AllPrimeAG2AndF7Exact22.lean`):**
   - Universal all-prime $(p-2)$-AP $\iff (k, p-3)$-arc equivalence (`all_prime_p_minus_2_ap_iff_arc`) and point-pencil ceiling $r_{p-2}(\mathbb{F}_p^2) \le 1 + (p+1)(p-4)$ (`all_prime_ag2_upper`) for every prime $p \ge 5$.
   - Exact $r_3(\mathbb{F}_5^2) = 6$ (`r3_F5_sq_exact_6`) via the 6-point anisotropic conic $x^2 - 2y^2 \equiv 1 \pmod 5$ and odd-parity saturation.
   - Complete pure-kernel elementary proof of **$r_5(\mathbb{F}_7^2) = 22$** (`r5_F7_sq_exact_22`): explicit 22-point $(22,4)$-arc witness + elementary affine-geometry double-counting ruling out $(23,4)$-arcs via `no_one_line` $\to 4t_2 + 3t_3 = 46 \to (t_0, t_2) \in \{(6,1), (5,7)\}$, parallel-class law $t_2 + 2t_0 \le 16$ killing $(5,7)$, and exterior-point deficit law on the unique 2-line killing $(6,1)$ ($6 \le 5$ contradiction) — **zero search, zero `native_decide`, zero external oracle**.
5. **Pillar 5 — Quantitative Erdős #3 $\leftrightarrow$ #142 Bridge (`Wave9Suite/QuantitativeErdos3Bridge.lean`):**
   - Exact rational discrete Abel summation by parts (`discrete_abel_summation_exact`).
   - Exact single-log (`single_log_rate_summable`: $O(N/(\log N)^2)$) and sharper double-log (`double_log_rate_summable`: $O(N/(\log N (\log\log N)^2))$) uniform reciprocal-sum bounds ($\le 1 + 2C$).
   - Sharp criticality separation (`log_density_diverges_unbounded`): explicit $\Theta(N/\log N)$ set whose reciprocal partial sums grow at least $R/4$ on $[1, 2^{2^R}-1]$.
   - Direct Pillar-1 $\to$ Pillar-5 conditional bridge (`dflow_summability_implies_erdos3`, `erdos3_from_dflow_decay`): proving that double-log decay of $\beta_k(2^m)$ implies uniform reciprocal summability for every globally $k$-AP-free subset of $\mathbb{N}^+$.

> **Explicit Open-Problem Boundary:** Erdős Problem #142 (asymptotic formula for $r_k(N)$), Erdős Problem #3 (the Erdős–Turán conjecture on arithmetic progressions in divergent reciprocal sets), Erdős Problem #160 (asymptotic exponent of $h(N)$), and the exact optimal Behrend constant $C_{4c}$ all remain **OPEN WORLDWIDE**. Pillar 5's transfer theorem `dflow_summability_implies_erdos3` is strictly conditional on its explicit D-Flow decay premise.

---

## Reproducible Verification Commands

```bash
lake build Wave9Suite Challenge Solution VerifyAxioms
lake env leanchecker --fresh Wave9Suite
lake env leanchecker --fresh Solution
lake env lean VerifyAxioms.lean
python3 scripts/check_readme_axioms.py
python3 scripts/verify_wave9_suite.py --tamper-test
sha256sum --strict -c CHECKSUMS.sha256
```

---

## Machine-Checked Kernel Axiom Audit (`VerifyAxioms.lean`)

Every single audited theorem across all 5 pillars and `Solution` depends **strictly on a subset of `[propext, Classical.choice, Quot.sound]`** (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms). Verified verbatim by `scripts/check_readme_axioms.py`:

| Pillar | Declaration | Lean 4.36.0 Axiom Footprint |
| --- | --- | --- |
| Pillar 1 | `Wave9Suite.AllKDFlow.all_k_dflow_lower_sandwich` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.all_k_dflow_upper_lift` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.dflow_potential_dual_upper` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.all_k_orbit_direction_gate` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.beta3_1_exact` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.beta3_2_exact` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.beta3_3_exact` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.beta3_4_exact` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.beta3_5_exact` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.beta4_1_exact` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.beta4_2_exact` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.beta4_3_exact` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.beta5_1_exact` | `[propext, Quot.sound]` |
| Pillar 1 | `Wave9Suite.AllKDFlow.beta5_2_exact` | `[propext, Quot.sound]` |
| Pillar 2 | `Wave9Suite.ChromaticRainbow160.vdw_chromatic_iff` | `[propext, Quot.sound]` |
| Pillar 2 | `Wave9Suite.ChromaticRainbow160.chromatic_pigeonhole_all_k` | `[propext, Quot.sound]` |
| Pillar 2 | `Wave9Suite.ChromaticRainbow160.erdos160_pair_packing_sharp` | `[propext, Quot.sound]` |
| Pillar 2 | `Wave9Suite.ChromaticRainbow160.erdos160_color_class_dflow_safe` | `[propext, Quot.sound]` |
| Pillar 2 | `Wave9Suite.ChromaticRainbow160.erdos160_general_k_prefix_free` | `[propext, Quot.sound]` |
| Pillar 2 | `Wave9Suite.ChromaticRainbow160.erdos160_to_r3_prefix_bridge` | `[propext, Quot.sound]` |
| Pillar 2 | `Wave9Suite.ChromaticRainbow160.erdos160_to_r3_full_cover_bridge` | `[propext, Quot.sound]` |
| Pillar 2 | `Wave9Suite.ChromaticRainbow160.erdos160_cyclic_r3_bound` | `[propext, Quot.sound]` |
| Pillar 3 | `Wave9Suite.CarryCaps.carry_automaton_3ap_iff` | `[propext, Classical.choice, Quot.sound]` |
| Pillar 3 | `Wave9Suite.CarryCaps.parity_firewall_2phase_sound` | `[propext, Classical.choice, Quot.sound]` |
| Pillar 3 | `Wave9Suite.CarryCaps.base6_2phase_sound` | `[propext, Classical.choice, Quot.sound]` |
| Pillar 3 | `Wave9Suite.CarryCaps.base14_2phase_sound` | `[propext, Classical.choice, Quot.sound]` |
| Pillar 3 | `Wave9Suite.CarryCaps.base4_size3_all_carry_contaminated` | `[]` (zero axioms) |
| Pillar 3 | `Wave9Suite.CarryCaps.correlated_cap_graph_lower_bound` | `[propext, Quot.sound]` |
| Pillar 3 | `Wave9Suite.CarryCaps.rect_free_not_3ap_free` | `[propext, Classical.choice, Quot.sound]` |
| Pillar 4 | `Wave9Suite.AllPrimeAG2.all_prime_p_minus_2_ap_iff_arc` | `[propext, Classical.choice, Quot.sound]` |
| Pillar 4 | `Wave9Suite.AllPrimeAG2.all_prime_ag2_upper` | `[propext, Classical.choice, Quot.sound]` |
| Pillar 4 | `Wave9Suite.AllPrimeAG2.r3_F5_sq_exact_6` | `[propext, Classical.choice, Quot.sound]` |
| Pillar 4 | `Wave9Suite.AllPrimeAG2.r5_F7_sq_exact_22` | `[propext, Classical.choice, Quot.sound]` |
| Pillar 5 | `Wave9Suite.QuantitativeErdos3.discrete_abel_summation_exact` | `[propext, Quot.sound]` |
| Pillar 5 | `Wave9Suite.QuantitativeErdos3.single_log_rate_summable` | `[propext, Quot.sound]` |
| Pillar 5 | `Wave9Suite.QuantitativeErdos3.double_log_rate_summable` | `[propext, Quot.sound]` |
| Pillar 5 | `Wave9Suite.QuantitativeErdos3.log_density_diverges_unbounded` | `[propext, Quot.sound]` |
| Pillar 5 | `Wave9Suite.QuantitativeErdos3.dflow_summability_implies_erdos3` | `[propext, Quot.sound]` |
| Pillar 5 | `Wave9Suite.QuantitativeErdos3.erdos3_from_dflow_decay` | `[propext, Quot.sound]` |
| Master | `Wave9Suite.Solution.wave9_finite_crowns_solved` | `[propext, Classical.choice, Quot.sound]` |
| Master | `Wave9Suite.Solution.wave9_pillar1_universal_dflow_sandwich` | `[propext, Quot.sound]` |
| Master | `Wave9Suite.Solution.wave9_pillar2_erdos160_sharp_bridges` | `[propext, Quot.sound]` |
| Master | `Wave9Suite.Solution.wave9_pillar3_carry_firewall_and_target11` | `[propext, Classical.choice, Quot.sound]` |
| Master | `Wave9Suite.Solution.wave9_pillar4_all_prime_ag2` | `[propext, Classical.choice, Quot.sound]` |
| Master | `Wave9Suite.Solution.wave9_pillar5_erdos3_separation_and_dflow_bridge` | `[propext, Quot.sound]` |

---

## Companion Monograph & Provenance

- **Paper source:** `paper/Donahue_2026_DFlow_Rainbow160_CarryCaps_AG2_Erdos3.tex`
- **Compiled PDF:** `paper/Donahue_2026_DFlow_Rainbow160_CarryCaps_AG2_Erdos3.pdf`
- **Clean-room arXiv tarball:** `paper/arxiv_submission.tar.gz`
- **Cryptographic manifest & RFC 3161 TSA seal:** `CHECKSUMS.sha256` & `CHECKSUMS.sha256.tsr`
- **AI Assistance Disclosure:** AI coding and proof-engineering tools were used during proof search, Lean 4 formalization, and manuscript drafting. All mathematical claims in this repository are independently verified by the Lean 4.36.0 kernel (`leanchecker --fresh`) and the zero-float exact-rational Python oracle (`scripts/verify_wave9_suite.py`).
