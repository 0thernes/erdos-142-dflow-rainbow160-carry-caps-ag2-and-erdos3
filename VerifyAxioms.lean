import Solution

/-!
# Wave-9 Kernel Axiom Audit

Prints the complete axiom dependency footprint of EVERY primary theorem across
all 5 pillars and `Solution`. Every declaration MUST depend strictly on a subset of
`{propext, Classical.choice, Quot.sound}` — ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/

-- Pillar 1: Universal All-k D-Flow & 10 Exact Crowns
#print axioms Wave9Suite.AllKDFlow.all_k_dflow_lower_sandwich
#print axioms Wave9Suite.AllKDFlow.all_k_dflow_upper_lift
#print axioms Wave9Suite.AllKDFlow.dflow_potential_dual_upper
#print axioms Wave9Suite.AllKDFlow.all_k_orbit_direction_gate
#print axioms Wave9Suite.AllKDFlow.beta3_1_exact
#print axioms Wave9Suite.AllKDFlow.beta3_2_exact
#print axioms Wave9Suite.AllKDFlow.beta3_3_exact
#print axioms Wave9Suite.AllKDFlow.beta3_4_exact
#print axioms Wave9Suite.AllKDFlow.beta3_5_exact
#print axioms Wave9Suite.AllKDFlow.beta4_1_exact
#print axioms Wave9Suite.AllKDFlow.beta4_2_exact
#print axioms Wave9Suite.AllKDFlow.beta4_3_exact
#print axioms Wave9Suite.AllKDFlow.beta5_1_exact
#print axioms Wave9Suite.AllKDFlow.beta5_2_exact

-- Pillar 2: Van der Waerden / Chromatic Duality & Sharp Erdős #160 Bridges
#print axioms Wave9Suite.ChromaticRainbow160.vdw_chromatic_iff
#print axioms Wave9Suite.ChromaticRainbow160.chromatic_pigeonhole_all_k
#print axioms Wave9Suite.ChromaticRainbow160.erdos160_pair_packing_sharp
#print axioms Wave9Suite.ChromaticRainbow160.erdos160_color_class_dflow_safe
#print axioms Wave9Suite.ChromaticRainbow160.erdos160_general_k_prefix_free
#print axioms Wave9Suite.ChromaticRainbow160.erdos160_to_r3_prefix_bridge
#print axioms Wave9Suite.ChromaticRainbow160.erdos160_to_r3_full_cover_bridge
#print axioms Wave9Suite.ChromaticRainbow160.erdos160_cyclic_r3_bound

-- Pillar 3: Signed Carry Transducers, Parity Firewalls, Cap Graphs & Target #11
#print axioms Wave9Suite.CarryCaps.carry_automaton_3ap_iff
#print axioms Wave9Suite.CarryCaps.parity_firewall_2phase_sound
#print axioms Wave9Suite.CarryCaps.base6_2phase_sound
#print axioms Wave9Suite.CarryCaps.base14_2phase_sound
#print axioms Wave9Suite.CarryCaps.base4_size3_all_carry_contaminated
#print axioms Wave9Suite.CarryCaps.correlated_cap_graph_lower_bound
#print axioms Wave9Suite.CarryCaps.rect_free_not_3ap_free

-- Pillar 4: Universal All-Prime AG(2, p), r_3(F_5^2) = 6, and Complete Pure-Kernel r_5(F_7^2) = 22
#print axioms Wave9Suite.AllPrimeAG2.all_prime_p_minus_2_ap_iff_arc
#print axioms Wave9Suite.AllPrimeAG2.all_prime_ag2_upper
#print axioms Wave9Suite.AllPrimeAG2.r3_F5_sq_exact_6
#print axioms Wave9Suite.AllPrimeAG2.r5_F7_sq_exact_22

-- Pillar 5: Quantitative Erdős #3 ↔ #142 Bridge
#print axioms Wave9Suite.QuantitativeErdos3.discrete_abel_summation_exact
#print axioms Wave9Suite.QuantitativeErdos3.single_log_rate_summable
#print axioms Wave9Suite.QuantitativeErdos3.double_log_rate_summable
#print axioms Wave9Suite.QuantitativeErdos3.log_density_diverges_unbounded
#print axioms Wave9Suite.QuantitativeErdos3.dflow_summability_implies_erdos3
#print axioms Wave9Suite.QuantitativeErdos3.erdos3_from_dflow_decay

-- Master Solution
#print axioms Wave9Suite.Solution.wave9_finite_crowns_solved
#print axioms Wave9Suite.Solution.wave9_pillar1_universal_dflow_sandwich
#print axioms Wave9Suite.Solution.wave9_pillar2_erdos160_sharp_bridges
#print axioms Wave9Suite.Solution.wave9_pillar3_carry_firewall_and_target11
#print axioms Wave9Suite.Solution.wave9_pillar4_all_prime_ag2
#print axioms Wave9Suite.Solution.wave9_pillar5_erdos3_separation_and_dflow_bridge
