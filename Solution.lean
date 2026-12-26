import Challenge

/-!
# Wave-9 Five-Pillar Master Solution

Unconditional proofs discharging `Wave9Suite.Challenge.Wave9FiniteCrownsSpec` and
re-exporting all universal symbolic theorems across all 5 pillars.
-/

namespace Wave9Suite.Solution

open Wave9Suite
open Wave9Suite.AllKDFlow
open Wave9Suite.ChromaticRainbow160
open Wave9Suite.CarryCaps
open Wave9Suite.AllPrimeAG2
open Wave9Suite.QuantitativeErdos3
open Wave9Suite.Challenge

theorem wave9_finite_crowns_solved : Wave9FiniteCrownsSpec :=
  ⟨beta3_1_exact, beta3_2_exact, beta3_3_exact, beta3_4_exact, beta3_5_exact,
   beta4_1_exact, beta4_2_exact, beta4_3_exact, beta5_1_exact, beta5_2_exact,
   r3_F5_sq_exact_6, r5_F7_sq_exact_22⟩

theorem wave9_pillar1_universal_dflow_sandwich {k D N R : Nat} (hk : 2 ≤ k)
    (hD : N - 1 ≤ (k - 1) * D) (hRk : RkLe k N R)
    (W : PeriodicWord) (hsafe : IsDSafePeriodic k D W) :
    N * W.weight ≤ W.period * R :=
  all_k_dflow_lower_sandwich hk hD hRk W hsafe

theorem wave9_pillar2_erdos160_sharp_bridges {c N M R1 R2 R4 : Nat}
    (hc : 2 ≤ c) (hMN : M ≤ N) (hM : 3 * M ≤ 2 * N + 1) (hR : 3 * (N - M) ≤ 2 * N + 1)
    {col : Nat → Nat} (h : IsK3Rainbow 4 c N col)
    (hR1 : RkLe 3 M R1) (hR2 : RkLe 3 (N - M) R2) (hR4 : RkLe 4 N R4) :
    2 * N ≤ c * R4 ∧ N ≤ c * (R1 + R2) :=
  ⟨erdos160_pair_packing_sharp hc h hR4,
   erdos160_to_r3_full_cover_bridge hMN hM hR h hR1 hR2⟩

theorem wave9_pillar3_carry_firewall_and_target11 (n : Nat) :
    (∀ x y z : Nat → Nat,
      (∀ i, i < 2 * n → if i % 2 = 0 then base6S0 (x i) else base6S1 (x i)) →
      (∀ i, i < 2 * n → if i % 2 = 0 then base6S0 (y i) else base6S1 (y i)) →
      (∀ i, i < 2 * n → if i % 2 = 0 then base6S0 (z i) else base6S1 (z i)) →
      baseVal 6 (2 * n) x + baseVal 6 (2 * n) z = 2 * baseVal 6 (2 * n) y →
      ∀ i, i < 2 * n → x i = y i ∧ y i = z i) ∧
    (target11Set.length = 5 ∧ hasFourWordRect target11Set = false) :=
  ⟨base6_2phase_sound n, rect_free_not_3ap_free.1, rect_free_not_3ap_free.2.1⟩

theorem wave9_pillar4_all_prime_ag2 {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (A : Nat → Nat → Bool) :
    (IsKAPFreeFp2 (p - 2) p A ↔ IsArcFp2 p (p - 3) A) ∧
    (IsKAPFreeFp2 (p - 2) p A → cardFp2 p A ≤ 1 + (p + 1) * (p - 4)) :=
  ⟨all_prime_p_minus_2_ap_iff_arc hp hp5 A, all_prime_ag2_upper hp hp5 A⟩

theorem wave9_pillar5_erdos3_separation_and_dflow_bridge (R : Nat) :
    QRat.mkPos (R : Int) 4 (by decide) ≤ harmonicSum (2 ^ (2 ^ R) - 1) logDensitySet :=
  log_density_diverges_unbounded R

end Wave9Suite.Solution
