import Wave9Suite.Core

/-!
# Pillar 1: Universal All-k D-Flow Equivalence, Potential Duality, Direction Gate & Exact Crowns

Zero-Mathlib Lean 4.36.0 formalization of:
1. Universal all-k (`k ≥ 3`) D-Flow periodic-vs-interval sandwich (`all_k_dflow_lower_sandwich`,
   `all_k_dflow_upper_lift`), proving `β_k(D_N) ≤ r_k(N)/N ≤ (1 + (k-1)D_N/N) β_k(D_N) < 2 β_k(D_N)`.
2. Universal all-k Karp rational potential duality (`dflow_potential_dual_upper`):
   any integer potential `V` on `(k-1)*D`-bit histories with `q * b + V(u) - V(v) ≤ p`
   on every legal edge certifies `q * weight(W) ≤ p * period(W)` for ALL periods `P ≥ 1`.
3. Ten exact pure-kernel primal = dual `β_k(D)` crowns (`0` `native_decide`, `0` `Classical.choice`):
   `β_3(1)=2/3`, `β_3(2)=2/3`, `β_3(3)=1/2`, `β_3(4)=4/9`, `β_3(5)=4/9`,
   `β_4(1)=3/4`, `β_4(2)=2/3`, `β_4(3)=2/3`, `β_5(1)=4/5`, `β_5(2)=4/5`.
4. Universal all-k Orbit-Direction Sparsity Gate (`all_k_orbit_direction_gate`) and
   D-Flow scale monotonicity (`dflow_scale_monotonicity`).
-/

namespace Wave9Suite.AllKDFlow

/-- A periodic binary word of period `P > 0`. -/
structure PeriodicWord where
  period : Nat
  period_pos : 0 < period
  bit : Nat → Bool
  periodic : ∀ t : Nat, bit (t + period) = bit t

namespace PeriodicWord

def weight (W : PeriodicWord) : Nat :=
  natSum W.period (fun t => b2n (W.bit t))

theorem bit_add_mul_period (W : PeriodicWord) (t m : Nat) :
    W.bit (t + m * W.period) = W.bit t := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, W.periodic, ih]

theorem bit_mod_eq (W : PeriodicWord) (t : Nat) :
    W.bit (t % W.period) = W.bit t := by
  have hdiv : t % W.period + (t / W.period) * W.period = t := by
    have := Nat.div_add_mod t W.period
    rw [Nat.mul_comm] at this
    omega
  conv => rhs; rw [← hdiv]
  exact (bit_add_mul_period W (t % W.period) (t / W.period)).symm

theorem sum_shifted_period (W : PeriodicWord) (s : Nat) :
    natSum W.period (fun t => b2n (W.bit (t + s))) = W.weight := by
  induction s with
  | zero =>
    unfold weight
    exact natSum_congr (fun i _ => by simp)
  | succ r ih =>
    have hsplit : natSum (W.period + 1) (fun t => b2n (W.bit (t + r))) =
                  b2n (W.bit r) + natSum W.period (fun t => b2n (W.bit (t + (r + 1)))) := by
      have h1 := natSum_split 1 W.period (fun t => b2n (W.bit (t + r)))
      rw [Nat.add_comm 1 W.period] at h1
      rw [h1]
      simp only [natSum_succ, natSum_zero, Nat.zero_add]
      congr 1
      exact natSum_congr (fun i _ => by congr 2; omega)
    have hlast : W.bit (W.period + r) = W.bit r := by
      rw [Nat.add_comm, W.periodic]
    rw [natSum_succ, hlast] at hsplit
    omega

def ofList (bs : List Bool) (hne : 0 < bs.length) : PeriodicWord where
  period := bs.length
  period_pos := hne
  bit := fun t => bs.getD (t % bs.length) false
  periodic := by
    intro t
    have h : (t + bs.length) % bs.length = t % bs.length := Nat.add_mod_right t bs.length
    rw [h]

end PeriodicWord

/-- A periodic word `W` is `(k, D)`-safe iff for every start `t` and step `1 ≤ d ≤ D`,
    not all `k` positions `t + j * d` (`j < k`) have `bit = true`. -/
def IsDSafePeriodic (k D : Nat) (W : PeriodicWord) : Prop :=
  ∀ t d : Nat, 0 < d → d ≤ D → ∃ j : Nat, j < k ∧ W.bit (t + j * d) = false

theorem dflow_scale_monotonicity {k D1 D2 : Nat} {W : PeriodicWord}
    (hD : D1 ≤ D2) (h : IsDSafePeriodic k D2 W) : IsDSafePeriodic k D1 W :=
  fun t d hd1 hd2 => h t d hd1 (Nat.le_trans hd2 hD)

/-- **Universal All-k D-Flow Lower Sandwich:**
    For every `k ≥ 2`, `N ≥ 1`, `D` with `N - 1 ≤ (k - 1) * D`, and EVERY `(k, D)`-safe
    periodic word `W`, some length-`N` window of `W` is `k`-AP-free and has size at least
    `N * W.weight / W.period`. Hence if `r_k(N) ≤ R`, then `N * W.weight ≤ W.period * R`. -/
theorem all_k_dflow_lower_sandwich {k D N R : Nat} (hk : 2 ≤ k)
    (hD : N - 1 ≤ (k - 1) * D) (hRk : RkLe k N R)
    (W : PeriodicWord) (hsafe : IsDSafePeriodic k D W) :
    N * W.weight ≤ W.period * R := by
  let f : Nat → Nat := fun s => cardOn N (fun x => W.bit (s + x))
  have hsum : natSum W.period f = N * W.weight := by
    show natSum W.period (fun s => natSum N (fun x => b2n (W.bit (s + x)))) = N * W.weight
    rw [natSum_swap]
    have hinner : ∀ x, x < N → natSum W.period (fun s => b2n (W.bit (s + x))) = W.weight :=
      fun x _ => W.sum_shifted_period x
    rw [natSum_congr hinner, natSum_const]
  obtain ⟨s, _, hge⟩ := natSum_exists_ge_avg W.period_pos f
  rw [hsum] at hge
  have hwin_safe : IsDSafeOn k D N (fun x => W.bit (s + x)) := by
    intro x d hd1 hd2 _
    obtain ⟨j, hj, hfalse⟩ := hsafe (s + x) d hd1 hd2
    refine ⟨j, hj, ?_⟩
    dsimp only
    rw [← Nat.add_assoc]
    exact hfalse
  have hwin_free : IsKAPFreeOn k N (fun x => W.bit (s + x)) :=
    isKAPFreeOn_of_dSafeOn hk hD hwin_safe
  have hleR : f s ≤ R := hRk (fun x => W.bit (s + x)) hwin_free
  exact Nat.le_trans hge (Nat.mul_le_mul_left W.period hleR)

/-- Zero-padded periodic lift of an interval subset `A ⊆ [0, N)` with `(k - 1) * D` guard zeros. -/
def zeroPadPeriodic (k D N : Nat) (hN : 0 < N) (A : Nat → Bool) : PeriodicWord where
  period := N + (k - 1) * D
  period_pos := Nat.add_pos_left hN _
  bit := fun t =>
    let r := t % (N + (k - 1) * D)
    if r < N then A r else false
  periodic := by
    intro t
    have h : (t + (N + (k - 1) * D)) % (N + (k - 1) * D) = t % (N + (k - 1) * D) :=
      Nat.add_mod_right t _
    simp only [h]

theorem zeroPadPeriodic_weight (k D N : Nat) (hN : 0 < N) (A : Nat → Bool) :
    (zeroPadPeriodic k D N hN A).weight = cardOn N A := by
  unfold PeriodicWord.weight zeroPadPeriodic cardOn
  rw [natSum_split N ((k - 1) * D)]
  have h1 : natSum N (fun t => b2n (if t % (N + (k - 1) * D) < N then A (t % (N + (k - 1) * D)) else false)) =
            natSum N (fun t => b2n (A t)) := by
    refine natSum_congr (fun i hi => ?_)
    have hlt : i < N + (k - 1) * D := Nat.lt_of_lt_of_le hi (Nat.le_add_right N _)
    rw [Nat.mod_eq_of_lt hlt, ite_pos hi]
  have h2 : natSum ((k - 1) * D) (fun i =>
              b2n (if (N + i) % (N + (k - 1) * D) < N then A ((N + i) % (N + (k - 1) * D)) else false)) = 0 := by
    have hz : natSum ((k - 1) * D) (fun i =>
                b2n (if (N + i) % (N + (k - 1) * D) < N then A ((N + i) % (N + (k - 1) * D)) else false)) =
              natSum ((k - 1) * D) (fun _ => 0) := by
      refine natSum_congr (fun i hi => ?_)
      have hlt : N + i < N + (k - 1) * D := Nat.add_lt_add_left hi N
      rw [Nat.mod_eq_of_lt hlt, ite_neg (by omega)]
      rfl
    rw [hz, natSum_const, Nat.mul_zero]
  rw [h1, h2, Nat.add_zero]

/-- **Universal All-k D-Flow Upper Lift:**
    Every `k`-AP-free subset `A ⊆ [0, N)` lifts via `(k - 1) * D` zero-padding to a `(k, D)`-safe
    periodic word of period `N + (k - 1) * D` and weight `cardOn N A`.
    At `D = D_N = (N - 1) / (k - 1)`, `period < 2 * N`, completing the factor-`< 2` sandwich. -/
theorem all_k_dflow_upper_lift {k D N : Nat} (hk : 2 ≤ k) (hN : 0 < N)
    {A : Nat → Bool} (hfree : IsKAPFreeOn k N A) :
    IsDSafePeriodic k D (zeroPadPeriodic k D N hN A) ∧
    (zeroPadPeriodic k D N hN A).period = N + (k - 1) * D ∧
    (zeroPadPeriodic k D N hN A).weight = cardOn N A := by
  refine ⟨?_, rfl, zeroPadPeriodic_weight k D N hN A⟩
  intro t d hd1 hd2
  let P := N + (k - 1) * D
  let r := t % P
  have hP : 0 < P := Nat.add_pos_left hN _
  have hr : r < P := Nat.mod_lt t hP
  by_cases hrN : r < N
  · by_cases hlast : r + (k - 1) * d < N
    · obtain ⟨j, hj, hAf⟩ := hfree r d hd1 hlast
      refine ⟨j, hj, ?_⟩
      show (if (t + j * d) % P < N then A ((t + j * d) % P) else false) = false
      have hmod : (t + j * d) % P = r + j * d := by
        have hjl : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        have hltP : r + j * d < P := by omega
        calc (t + j * d) % P = (r + j * d) % P := (Nat.mod_add_mod t P (j * d)).symm
          _ = r + j * d := Nat.mod_eq_of_lt hltP
      have hjN : r + j * d < N := by
        have hjl : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      rw [hmod, ite_pos hjN]
      exact hAf
    · refine ⟨k - 1, by omega, ?_⟩
      show (if (t + (k - 1) * d) % P < N then A ((t + (k - 1) * d) % P) else false) = false
      have hkd : (k - 1) * d ≤ (k - 1) * D := Nat.mul_le_mul_left (k - 1) hd2
      have hltP : r + (k - 1) * d < P := by omega
      have hmod : (t + (k - 1) * d) % P = r + (k - 1) * d := by
        calc (t + (k - 1) * d) % P = (r + (k - 1) * d) % P := (Nat.mod_add_mod t P ((k - 1) * d)).symm
          _ = r + (k - 1) * d := Nat.mod_eq_of_lt hltP
      rw [hmod, ite_neg hlast]
  · refine ⟨0, by omega, ?_⟩
    show (if (t + 0 * d) % P < N then A ((t + 0 * d) % P) else false) = false
    simp only [Nat.zero_mul, Nat.add_zero]
    rw [ite_neg hrN]

/-! ### Balanced-Tree Universal Verification Helpers (Zero `native_decide`) -/

def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, p => p lo
  | d + 1, lo, p => allPow2 d lo p && allPow2 d (lo + 2 ^ d) p

theorem of_allPow2_aux : ∀ (d lo : Nat) (p : Nat → Bool),
    allPow2 d lo p = true → ∀ i, lo ≤ i → i < lo + 2 ^ d → p i = true
  | 0, lo, p, h, i, h1, h2 => by
    have heq : i = lo := by omega
    rw [heq]; exact h
  | d + 1, lo, p, h, i, h1, h2 => by
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ]; omega
    by_cases hmid : i < lo + 2 ^ d
    · exact of_allPow2_aux d lo p h.1 i h1 hmid
    · exact of_allPow2_aux d (lo + 2 ^ d) p h.2 i (by omega) (by omega)

theorem of_allPow2 {d : Nat} {p : Nat → Bool} (h : allPow2 d 0 p = true) :
    ∀ i, i < 2 ^ d → p i = true :=
  fun i hi => of_allPow2_aux d 0 p h i (Nat.zero_le i) (by simpa using hi)

/-! ### Universal All-k Rational Potential Duality on De Bruijn History Graphs -/

/-- Bit `j` of integer `s` (`0`-indexed from LSB). -/
def bitAt (s j : Nat) : Bool := ((s >>> j) &&& 1) == 1

/-- Encoded `L`-bit history immediately preceding time `t + L` in word `W`:
    bit `j` (`0 ≤ j < L`) holds `W.bit (t + L - 1 - j)`. -/
def histOf (W : PeriodicWord) (L t : Nat) : Nat :=
  natSum L (fun j => b2n (W.bit (t + L - 1 - j)) * 2 ^ j)

theorem bit_zero_test (x : Nat) : ((x &&& 1) == 1) = (x % 2 == 1) := by
  have h : x &&& 1 = x % 2 := Nat.and_one_is_mod x
  rw [h]

theorem natSum_pow2_lt (L : Nat) (f : Nat → Bool) :
    natSum L (fun j => b2n (f j) * 2 ^ j) < 2 ^ L := by
  induction L with
  | zero => simp [natSum]
  | succ m ih =>
    rw [natSum_succ, Nat.pow_succ]
    have hbm : b2n (f m) ≤ 1 := by unfold b2n; cases f m <;> decide
    have hmul : b2n (f m) * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ hbm
    omega

theorem natSum_pow2_bitAt (L : Nat) (f : Nat → Bool) :
    ∀ j, j < L → bitAt (natSum L (fun i => b2n (f i) * 2 ^ i)) j = f j := by
  induction L with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have hstep : natSum (m + 1) (fun i => b2n (f i) * 2 ^ i) =
                 natSum m (fun i => b2n (f i) * 2 ^ i) + b2n (f m) * 2 ^ m := rfl
    rw [hstep]
    unfold bitAt
    rw [Nat.shiftRight_eq_div_pow, bit_zero_test]
    by_cases hjm : j < m
    · have hd : m = j + (m - j) := by omega
      have hdiv_pow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← Nat.pow_add, ← hd]
      have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
      have hmul_div : (natSum m (fun i => b2n (f i) * 2 ^ i) + b2n (f m) * 2 ^ m) / 2 ^ j =
                      natSum m (fun i => b2n (f i) * 2 ^ i) / 2 ^ j + b2n (f m) * 2 ^ (m - j) := by
        rw [hdiv_pow, ← Nat.mul_assoc, Nat.mul_comm (b2n (f m)) (2 ^ j), Nat.mul_assoc]
        exact Nat.add_mul_div_left _ _ hpos
      rw [hmul_div]
      have heven : 2 ∣ 2 ^ (m - j) := by
        have hmj : m - j = (m - j - 1) + 1 := by omega
        rw [hmj, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      obtain ⟨c, hc⟩ := heven
      rw [hc, ← Nat.mul_assoc, Nat.mul_comm (b2n (f m)) _, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      have := ih j hjm
      unfold bitAt at this
      rw [Nat.shiftRight_eq_div_pow, bit_zero_test] at this
      exact this
    · have heq : j = m := by omega
      rw [heq]
      have hlt : natSum m (fun i => b2n (f i) * 2 ^ i) < 2 ^ m := natSum_pow2_lt m f
      have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
      unfold b2n
      cases f m <;> decide

theorem histOf_lt (W : PeriodicWord) (L t : Nat) : histOf W L t < 2 ^ L :=
  natSum_pow2_lt L _

theorem histOf_bitAt (W : PeriodicWord) (L t j : Nat) (hj : j < L) :
    bitAt (histOf W L t) j = W.bit (t + L - 1 - j) :=
  natSum_pow2_bitAt L (fun i => W.bit (t + L - 1 - i)) j hj

theorem histOf_step (W : PeriodicWord) (L t : Nat) :
    histOf W L (t + 1) = ((histOf W L t * 2) + b2n (W.bit (t + L))) % (2 ^ L) := by
  cases L with
  | zero => simp [histOf, natSum, Nat.mod_one]
  | succ m =>
    have hlhs : histOf W (m + 1) (t + 1) =
                b2n (W.bit (t + (m + 1))) + 2 * natSum m (fun i => b2n (W.bit (t + m - i)) * 2 ^ i) := by
      unfold histOf
      have hsp := natSum_split 1 m (fun j => b2n (W.bit (t + 1 + (m + 1) - 1 - j)) * 2 ^ j)
      rw [Nat.add_comm 1 m] at hsp
      rw [hsp]
      simp only [natSum_succ, natSum_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
      have h0 : t + 1 + (m + 1) - 1 - 0 = t + (m + 1) := by omega
      rw [h0]
      congr 1
      rw [← natSum_mul_left]
      refine natSum_congr (fun i _ => ?_)
      have hi : t + 1 + (m + 1) - 1 - (1 + i) = t + m - i := by omega
      rw [hi, Nat.pow_add, Nat.pow_one]
      ac_rfl
    have hrhs_expand : histOf W (m + 1) t =
        natSum m (fun i => b2n (W.bit (t + m - i)) * 2 ^ i) + b2n (W.bit t) * 2 ^ m := by
      unfold histOf
      rw [natSum_succ]
      have hm0 : t + (m + 1) - 1 - m = t := by omega
      rw [hm0]
      have hsub : natSum m (fun j => b2n (W.bit (t + (m + 1) - 1 - j)) * 2 ^ j) =
                  natSum m (fun i => b2n (W.bit (t + m - i)) * 2 ^ i) :=
        natSum_congr (fun i _ => by
          have h1 : t + (m + 1) - 1 - i = t + m - i := by omega
          rw [h1])
      rw [hsub]
    rw [hlhs, hrhs_expand]
    have hmul : (natSum m (fun i => b2n (W.bit (t + m - i)) * 2 ^ i) + b2n (W.bit t) * 2 ^ m) * 2 +
                b2n (W.bit (t + (m + 1))) =
                (b2n (W.bit (t + (m + 1))) + 2 * natSum m (fun i => b2n (W.bit (t + m - i)) * 2 ^ i)) +
                b2n (W.bit t) * 2 ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
      omega
    rw [hmul, Nat.add_mul_mod_self_right]
    have hlt : b2n (W.bit (t + (m + 1))) + 2 * natSum m (fun i => b2n (W.bit (t + m - i)) * 2 ^ i) <
               2 ^ (m + 1) := by
      have h1 := natSum_pow2_lt m (fun i => W.bit (t + m - i))
      have h2 : b2n (W.bit (t + (m + 1))) ≤ 1 := by unfold b2n; cases W.bit _ <;> decide
      rw [Nat.pow_succ]
      omega
    exact (Nat.mod_eq_of_lt hlt).symm

theorem histOf_periodic (W : PeriodicWord) (L t : Nat) :
    histOf W L (t + W.period) = histOf W L t := by
  unfold histOf
  refine natSum_congr (fun j hj => ?_)
  have heq : t + W.period + L - 1 - j = (t + L - 1 - j) + W.period := by omega
  rw [heq, W.periodic]

/-- Boolean check: does `s` (`L`-bit history) contain NO internal `(k, D)`-AP? -/
def histIsSafe (k D : Nat) (s : Nat) : Bool :=
  let L := (k - 1) * D
  (List.range D).all fun d0 =>
    let d := d0 + 1
    (List.range L).all fun start =>
      if start + (k - 1) * d < L then
        !((List.range k).all fun j => bitAt s (start + j * d))
      else true

/-- Boolean check: can we append bit `1` to `L`-bit history `s` without completing a `k`-AP of step `≤ D`? -/
def canAppendOne (k D : Nat) (s : Nat) : Bool :=
  (List.range D).all fun d0 =>
    let d := d0 + 1
    !((List.range (k - 1)).all fun j0 => bitAt s ((j0 + 1) * d - 1))

/-- Edge-potential inequality checker at state `s` for ceiling `p / q`. -/
def checkDFlowEdge (k D p q : Nat) (V : Nat → Int) (s : Nat) : Bool :=
  let L := (k - 1) * D
  let modN := 2 ^ L
  if !histIsSafe k D s then true
  else
    let s0 := (s * 2) % modN
    let s1 := (s * 2 + 1) % modN
    let ok0 := decide (V s - V s0 ≤ (p : Int))
    let ok1 := if canAppendOne k D s then decide ((q : Int) + V s - V s1 ≤ (p : Int)) else true
    ok0 && ok1

theorem histIsSafe_of_dSafePeriodic {k D : Nat} {W : PeriodicWord}
    (hk : 2 ≤ k) (_hD : 1 ≤ D) (hsafe : IsDSafePeriodic k D W) (t : Nat) :
    histIsSafe k D (histOf W ((k - 1) * D) t) = true := by
  unfold histIsSafe
  rw [List.all_eq_true]
  intro d0 hd0
  rw [List.mem_range] at hd0
  rw [List.all_eq_true]
  intro start hstart
  rw [List.mem_range] at hstart
  split
  · rename_i hlt
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hall
    rw [List.all_eq_true] at hall
    let d := d0 + 1
    let L := (k - 1) * D
    let base := t + L - 1 - (start + (k - 1) * d)
    obtain ⟨j, hj, hfalse⟩ := hsafe base d (by omega) (by omega)
    let j' := k - 1 - j
    have hj' : j' ∈ List.range k := List.mem_range.mpr (by omega)
    have hbit := hall j' hj'
    have hidx : start + j' * d < L := by
      have hle1 : j' * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by dsimp only [j']; omega)
      have hlt' : start + (k - 1) * d < L := hlt
      omega
    rw [histOf_bitAt W L t (start + j' * d) hidx] at hbit
    have hpos : t + L - 1 - (start + j' * d) = base + j * d := by
      have hmul : j' * d + j * d = (k - 1) * d := by
        dsimp only [j']
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hlt' : start + (k - 1) * d < L := hlt
      dsimp only [base]
      omega
    rw [hpos, hfalse] at hbit
    cases hbit
  · rfl

theorem canAppendOne_of_dSafePeriodic {k D : Nat} {W : PeriodicWord}
    (hk : 2 ≤ k) (_hD : 1 ≤ D) (hsafe : IsDSafePeriodic k D W)
    (t : Nat) (h1 : W.bit (t + (k - 1) * D) = true) :
    canAppendOne k D (histOf W ((k - 1) * D) t) = true := by
  unfold canAppendOne
  rw [List.all_eq_true]
  intro d0 hd0
  rw [List.mem_range] at hd0
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hall
  rw [List.all_eq_true] at hall
  let d := d0 + 1
  let L := (k - 1) * D
  let base := t + L - (k - 1) * d
  obtain ⟨j, hj, hfalse⟩ := hsafe base d (by omega) (by omega)
  by_cases hjtop : j = k - 1
  · have hpos : base + j * d = t + L := by
      have hle : (k - 1) * d ≤ L := Nat.mul_le_mul_left (k - 1) (by omega)
      rw [hjtop]; omega
    rw [hpos, h1] at hfalse
    cases hfalse
  · let j0 := k - 2 - j
    have hj0 : j0 ∈ List.range (k - 1) := List.mem_range.mpr (by omega)
    have hbit := hall j0 hj0
    have hidx : (j0 + 1) * d - 1 < L := by
      have h1' : (j0 + 1) * d ≤ (k - 1) * D :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2' : 1 ≤ (j0 + 1) * d := Nat.mul_pos (by omega) (by omega)
      omega
    rw [histOf_bitAt W L t ((j0 + 1) * d - 1) hidx] at hbit
    have hpos : t + L - 1 - ((j0 + 1) * d - 1) = base + j * d := by
      have h1' : 1 ≤ (j0 + 1) * d := Nat.mul_pos (by omega) (by omega)
      have h2' : (j0 + 1) * d + j * d = (k - 1) * d := by
        rw [← Nat.add_mul]
        congr 1; omega
      have h3' : (k - 1) * d ≤ L := Nat.mul_le_mul_left (k - 1) (by omega)
      omega
    rw [hpos, hfalse] at hbit
    cases hbit

/-- **Universal All-k Karp Potential Duality Theorem:**
    If an integer potential `V` satisfies `checkDFlowEdge k D p q V s = true` for all
    `s < 2 ^ ((k - 1) * D)`, then EVERY `(k, D)`-safe periodic word `W` of ANY period `P ≥ 1`
    satisfies `q * W.weight ≤ p * W.period`. -/
theorem dflow_potential_dual_upper (k D p q : Nat) (hk : 2 ≤ k) (hD : 1 ≤ D)
    (V : Nat → Int)
    (hV : ∀ s, s < 2 ^ ((k - 1) * D) → checkDFlowEdge k D p q V s = true)
    (W : PeriodicWord) (hsafe : IsDSafePeriodic k D W) :
    q * W.weight ≤ p * W.period := by
  let L := (k - 1) * D
  have hstep : ∀ t, t < W.period →
      (q : Int) * (b2n (W.bit (t + L)) : Int) + (V (histOf W L t) - V (histOf W L (t + 1))) ≤ (p : Int) := by
    intro t _
    let s := histOf W L t
    have hslt : s < 2 ^ L := histOf_lt W L t
    have hedge := hV s hslt
    unfold checkDFlowEdge at hedge
    have hsafe_s : histIsSafe k D s = true := histIsSafe_of_dSafePeriodic hk hD hsafe t
    rw [hsafe_s] at hedge
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hedge
    have hnext := histOf_step W L t
    cases hbit : W.bit (t + L) with
    | false =>
      have h0 : V s - V ((s * 2) % 2 ^ L) ≤ (p : Int) := of_decide_eq_true hedge.1
      have hn : histOf W L (t + 1) = (s * 2) % 2 ^ L := by
        rw [hnext, hbit]; rfl
      rw [hn]
      change (q : Int) * (0 : Int) + (V s - V ((s * 2) % 2 ^ L)) ≤ (p : Int)
      omega
    | true =>
      have hcan := canAppendOne_of_dSafePeriodic hk hD hsafe t hbit
      have h1check := hedge.2
      rw [hcan, ite_pos rfl] at h1check
      have h1 : (q : Int) + V s - V ((s * 2 + 1) % 2 ^ L) ≤ (p : Int) := of_decide_eq_true h1check
      have hn : histOf W L (t + 1) = (s * 2 + 1) % 2 ^ L := by
        rw [hnext, hbit]; rfl
      rw [hn]
      change (q : Int) * (1 : Int) + (V s - V ((s * 2 + 1) % 2 ^ L)) ≤ (p : Int)
      omega
  have hsum_le := intSum_le hstep
  have hper0 : histOf W L W.period = histOf W L 0 := by
    have := histOf_periodic W L 0
    simpa only [Nat.zero_add] using this
  rw [intSum_add, intSum_telescope, hper0, intSum_const] at hsum_le
  have hsub0 : V (histOf W L 0) - V (histOf W L 0) = 0 := by omega
  rw [hsub0, Int.add_zero] at hsum_le
  have hwt_eq : intSum W.period (fun t => (q : Int) * (b2n (W.bit (t + L)) : Int)) =
                ((q * W.weight : Nat) : Int) := by
    have h1 : ∀ n (g : Nat → Nat), intSum n (fun i => (q : Int) * (g i : Int)) =
              ((q * natSum n g : Nat) : Int) := by
      intro n g
      induction n with
      | zero => simp [intSum, natSum]
      | succ m ih =>
        rw [intSum_succ, natSum_succ, Nat.mul_add, Int.natCast_add, ih, Int.natCast_mul, Int.natCast_mul]
    rw [h1 W.period (fun t => b2n (W.bit (t + L))), W.sum_shifted_period L]
  rw [hwt_eq] at hsum_le
  have hcast : ((q * W.weight : Nat) : Int) ≤ ((p * W.period : Nat) : Int) := by
    rw [Int.natCast_mul p W.period, Int.mul_comm (p : Int) (W.period : Int)]
    exact hsum_le
  exact Int.ofNat_le.mp hcast

/-- Sound finite-period boolean checker for `PeriodicWord.ofList`. -/
def checkListDSafe (k D : Nat) (bs : List Bool) : Bool :=
  let P := bs.length
  (List.range P).all fun i =>
    (List.range D).all fun d0 =>
      let d := d0 + 1
      !((List.range k).all fun j => bs.getD ((i + j * d) % P) false)

theorem PeriodicWord.ofList_dSafe (k D : Nat) (bs : List Bool) (hne : 0 < bs.length)
    (hchk : checkListDSafe k D bs = true) :
    IsDSafePeriodic k D (PeriodicWord.ofList bs hne) := by
  intro t d hd1 hd2
  unfold checkListDSafe at hchk
  rw [List.all_eq_true] at hchk
  have hi : t % bs.length ∈ List.range bs.length := List.mem_range.mpr (Nat.mod_lt t hne)
  have h1 := hchk (t % bs.length) hi
  rw [List.all_eq_true] at h1
  have hd : d - 1 ∈ List.range D := List.mem_range.mpr (by omega)
  have h2 := h1 (d - 1) hd
  have hdeq : d - 1 + 1 = d := by omega
  rw [hdeq] at h2
  rw [Bool.not_eq_true', Bool.eq_false_iff] at h2
  have hneg : ∃ j, j < k ∧ bs.getD ((t % bs.length + j * d) % bs.length) false = false := by
    by_cases hex : ∃ j, j < k ∧ bs.getD ((t % bs.length + j * d) % bs.length) false = false
    · exact hex
    · exfalso; apply h2; rw [List.all_eq_true]; intro j hj
      rw [List.mem_range] at hj
      cases hb : bs.getD ((t % bs.length + j * d) % bs.length) false with
      | true => rfl
      | false => exact False.elim (hex ⟨j, hj, hb⟩)
  obtain ⟨j, hj, hfalse⟩ := hneg
  refine ⟨j, hj, ?_⟩
  show bs.getD ((t + j * d) % bs.length) false = false
  have hmod : (t + j * d) % bs.length = (t % bs.length + j * d) % bs.length :=
    (Nat.mod_add_mod t bs.length (j * d)).symm
  rw [hmod]
  exact hfalse

/-! ### Ten Exact Pure-Kernel Primal = Dual `β_k(D)` Crowns -/

def pot_beta3_1 (s : Nat) : Int :=
  (if s < 2 then (if s < 1 then 0 else 1) else (if s < 3 then 0 else 2))

def wit_beta3_1_bits : List Bool := [true, false, true]

def wit_beta3_1 : PeriodicWord := PeriodicWord.ofList wit_beta3_1_bits (by decide)

theorem beta3_1_potential_ok :
    allPow2 2 0 (checkDFlowEdge 3 1 2 3 pot_beta3_1) = true := by
  decide

theorem beta3_1_upper :
    ∀ W : PeriodicWord, IsDSafePeriodic 3 1 W → 3 * W.weight ≤ 2 * W.period := by
  intro W hsafe
  exact dflow_potential_dual_upper 3 1 2 3 (by decide) (by decide) pot_beta3_1
    (of_allPow2 beta3_1_potential_ok) W hsafe

theorem beta3_1_witness_safe : IsDSafePeriodic 3 1 wit_beta3_1 :=
  PeriodicWord.ofList_dSafe 3 1 wit_beta3_1_bits (by decide) (by decide)

theorem beta3_1_exact :
    (IsDSafePeriodic 3 1 wit_beta3_1 ∧ 3 * wit_beta3_1.weight = 2 * wit_beta3_1.period) ∧
    (∀ W : PeriodicWord, IsDSafePeriodic 3 1 W → 3 * W.weight ≤ 2 * W.period) :=
  ⟨⟨beta3_1_witness_safe, by decide⟩, beta3_1_upper⟩

def pot_beta3_2 (s : Nat) : Int :=
  (if s < 8 then (if s < 4 then (if s < 2 then (if s < 1 then 0 else 1) else (if s < 3 then 0 else 2)) else (if s < 6 then (if s < 5 then 0 else 1) else 0)) else (if s < 12 then (if s < 10 then (if s < 9 then 0 else 1) else (if s < 11 then 0 else 2)) else (if s < 14 then (if s < 13 then 0 else 1) else 0)))

def wit_beta3_2_bits : List Bool := [true, true, false]

def wit_beta3_2 : PeriodicWord := PeriodicWord.ofList wit_beta3_2_bits (by decide)

theorem beta3_2_potential_ok :
    allPow2 4 0 (checkDFlowEdge 3 2 2 3 pot_beta3_2) = true := by
  decide

theorem beta3_2_upper :
    ∀ W : PeriodicWord, IsDSafePeriodic 3 2 W → 3 * W.weight ≤ 2 * W.period := by
  intro W hsafe
  exact dflow_potential_dual_upper 3 2 2 3 (by decide) (by decide) pot_beta3_2
    (of_allPow2 beta3_2_potential_ok) W hsafe

theorem beta3_2_witness_safe : IsDSafePeriodic 3 2 wit_beta3_2 :=
  PeriodicWord.ofList_dSafe 3 2 wit_beta3_2_bits (by decide) (by decide)

theorem beta3_2_exact :
    (IsDSafePeriodic 3 2 wit_beta3_2 ∧ 3 * wit_beta3_2.weight = 2 * wit_beta3_2.period) ∧
    (∀ W : PeriodicWord, IsDSafePeriodic 3 2 W → 3 * W.weight ≤ 2 * W.period) :=
  ⟨⟨beta3_2_witness_safe, by decide⟩, beta3_2_upper⟩

def pot_beta3_3 (s : Nat) : Int :=
  (if s < 32 then (if s < 16 then (if s < 8 then (if s < 4 then (if s < 2 then (if s < 1 then 0 else 1) else (if s < 3 then 0 else 2)) else (if s < 6 then (if s < 5 then 0 else 1) else (if s < 7 then 1 else 0))) else (if s < 12 then (if s < 10 then (if s < 9 then 0 else 1) else (if s < 11 then 0 else 2)) else (if s < 14 then (if s < 13 then 0 else 2) else 0))) else (if s < 24 then (if s < 20 then (if s < 18 then (if s < 17 then 0 else 1) else (if s < 19 then 0 else 2)) else (if s < 22 then 0 else (if s < 23 then 1 else 0))) else (if s < 28 then (if s < 26 then (if s < 25 then 0 else 1) else (if s < 27 then 1 else 3)) else 0))) else (if s < 48 then (if s < 40 then (if s < 36 then (if s < 34 then (if s < 33 then 0 else 1) else (if s < 35 then 0 else 2)) else (if s < 38 then (if s < 37 then 0 else 1) else (if s < 39 then 1 else 0))) else (if s < 44 then (if s < 42 then (if s < 41 then 0 else 1) else 0) else (if s < 46 then (if s < 45 then 1 else 2) else 0))) else (if s < 56 then (if s < 52 then (if s < 50 then (if s < 49 then 0 else 1) else (if s < 51 then 0 else 2)) else (if s < 54 then 0 else (if s < 55 then 2 else 0))) else 0)))

def wit_beta3_3_bits : List Bool := [true, true, false, false, false, true, true, false]

def wit_beta3_3 : PeriodicWord := PeriodicWord.ofList wit_beta3_3_bits (by decide)

theorem beta3_3_potential_ok :
    allPow2 6 0 (checkDFlowEdge 3 3 1 2 pot_beta3_3) = true := by
  decide

theorem beta3_3_upper :
    ∀ W : PeriodicWord, IsDSafePeriodic 3 3 W → 2 * W.weight ≤ 1 * W.period := by
  intro W hsafe
  exact dflow_potential_dual_upper 3 3 1 2 (by decide) (by decide) pot_beta3_3
    (of_allPow2 beta3_3_potential_ok) W hsafe

theorem beta3_3_witness_safe : IsDSafePeriodic 3 3 wit_beta3_3 :=
  PeriodicWord.ofList_dSafe 3 3 wit_beta3_3_bits (by decide) (by decide)

theorem beta3_3_exact :
    (IsDSafePeriodic 3 3 wit_beta3_3 ∧ 2 * wit_beta3_3.weight = 1 * wit_beta3_3.period) ∧
    (∀ W : PeriodicWord, IsDSafePeriodic 3 3 W → 2 * W.weight ≤ 1 * W.period) :=
  ⟨⟨beta3_3_witness_safe, by decide⟩, beta3_3_upper⟩

def pot_beta3_4 (s : Nat) : Int :=
  (if s < 128 then (if s < 64 then (if s < 32 then (if s < 16 then (if s < 8 then (if s < 4 then (if s < 2 then (if s < 1 then 0 else 5) else (if s < 3 then 1 else 10)) else (if s < 6 then (if s < 5 then 0 else 6) else (if s < 7 then 6 else 0))) else (if s < 12 then (if s < 10 then (if s < 9 then 0 else 5) else (if s < 11 then 2 else 11)) else (if s < 14 then (if s < 13 then 2 else 11) else 0))) else (if s < 24 then (if s < 20 then (if s < 18 then (if s < 17 then 0 else 5) else (if s < 19 then 1 else 10)) else (if s < 22 then 0 else (if s < 23 then 7 else 0))) else (if s < 28 then (if s < 26 then (if s < 25 then 0 else 7) else (if s < 27 then 7 else 16)) else 0))) else (if s < 48 then (if s < 40 then (if s < 36 then (if s < 34 then (if s < 33 then 0 else 5) else (if s < 35 then 1 else 10)) else (if s < 38 then (if s < 37 then 0 else 6) else (if s < 39 then 6 else 0))) else (if s < 44 then (if s < 42 then (if s < 41 then 0 else 5) else 0) else (if s < 46 then (if s < 45 then 3 else 12) else 0))) else (if s < 56 then (if s < 52 then (if s < 50 then (if s < 49 then 0 else 5) else (if s < 51 then 3 else 12)) else (if s < 54 then (if s < 53 then 3 else 0) else (if s < 55 then 12 else 0))) else 0))) else (if s < 96 then (if s < 80 then (if s < 72 then (if s < 68 then (if s < 66 then (if s < 65 then 0 else 5) else (if s < 67 then 1 else 10)) else (if s < 70 then (if s < 69 then 0 else 6) else (if s < 71 then 6 else 0))) else (if s < 76 then (if s < 74 then 0 else (if s < 75 then 2 else 0)) else (if s < 78 then (if s < 77 then 2 else 0) else 0))) else (if s < 88 then (if s < 84 then (if s < 82 then (if s < 81 then 0 else 5) else (if s < 83 then 1 else 10)) else 0) else (if s < 92 then (if s < 90 then 0 else (if s < 91 then 8 else 0)) else 0))) else (if s < 112 then (if s < 104 then (if s < 100 then (if s < 98 then (if s < 97 then 0 else 5) else (if s < 99 then 1 else 10)) else (if s < 102 then (if s < 101 then 0 else 8) else (if s < 103 then 8 else 0))) else (if s < 108 then 0 else (if s < 110 then (if s < 109 then 8 else 0) else 0))) else 0))) else (if s < 192 then (if s < 160 then (if s < 144 then (if s < 136 then (if s < 132 then (if s < 130 then (if s < 129 then 0 else 5) else (if s < 131 then 1 else 10)) else (if s < 134 then (if s < 133 then 0 else 6) else (if s < 135 then 6 else 0))) else (if s < 140 then (if s < 138 then (if s < 137 then 0 else 5) else (if s < 139 then 2 else 11)) else (if s < 142 then (if s < 141 then 2 else 11) else 0))) else (if s < 152 then (if s < 148 then (if s < 146 then (if s < 145 then 0 else 5) else 0) else 0) else (if s < 156 then (if s < 154 then (if s < 153 then 0 else 7) else 0) else 0))) else (if s < 176 then (if s < 168 then (if s < 164 then (if s < 162 then (if s < 161 then 0 else 5) else (if s < 163 then 1 else 10)) else (if s < 166 then (if s < 165 then 0 else 6) else (if s < 167 then 6 else 0))) else 0) else (if s < 184 then (if s < 180 then (if s < 178 then (if s < 177 then 0 else 5) else 0) else (if s < 182 then (if s < 181 then 4 else 0) else 0)) else 0))) else (if s < 224 then (if s < 208 then (if s < 200 then (if s < 196 then (if s < 194 then (if s < 193 then 0 else 5) else (if s < 195 then 1 else 10)) else (if s < 198 then (if s < 197 then 0 else 6) else (if s < 199 then 6 else 0))) else (if s < 204 then (if s < 202 then 0 else (if s < 203 then 4 else 0)) else (if s < 206 then (if s < 205 then 4 else 0) else 0))) else (if s < 216 then (if s < 212 then (if s < 210 then (if s < 209 then 0 else 5) else 0) else 0) else (if s < 220 then (if s < 218 then (if s < 217 then 4 else 0) else 0) else 0))) else 0)))

def wit_beta3_4_bits : List Bool := [true, false, false, false, false, true, true, false, true]

def wit_beta3_4 : PeriodicWord := PeriodicWord.ofList wit_beta3_4_bits (by decide)

theorem beta3_4_potential_ok :
    allPow2 8 0 (checkDFlowEdge 3 4 4 9 pot_beta3_4) = true := by
  decide

theorem beta3_4_upper :
    ∀ W : PeriodicWord, IsDSafePeriodic 3 4 W → 9 * W.weight ≤ 4 * W.period := by
  intro W hsafe
  exact dflow_potential_dual_upper 3 4 4 9 (by decide) (by decide) pot_beta3_4
    (of_allPow2 beta3_4_potential_ok) W hsafe

theorem beta3_4_witness_safe : IsDSafePeriodic 3 4 wit_beta3_4 :=
  PeriodicWord.ofList_dSafe 3 4 wit_beta3_4_bits (by decide) (by decide)

theorem beta3_4_exact :
    (IsDSafePeriodic 3 4 wit_beta3_4 ∧ 9 * wit_beta3_4.weight = 4 * wit_beta3_4.period) ∧
    (∀ W : PeriodicWord, IsDSafePeriodic 3 4 W → 9 * W.weight ≤ 4 * W.period) :=
  ⟨⟨beta3_4_witness_safe, by decide⟩, beta3_4_upper⟩

def pot_beta3_5 (s : Nat) : Int :=
  (if s < 512 then (if s < 256 then (if s < 128 then (if s < 64 then (if s < 32 then (if s < 16 then (if s < 8 then (if s < 4 then (if s < 2 then (if s < 1 then 0 else 5) else (if s < 3 then 1 else 10)) else (if s < 6 then (if s < 5 then 0 else 6) else (if s < 7 then 6 else 0))) else (if s < 12 then (if s < 10 then (if s < 9 then 0 else 5) else (if s < 11 then 2 else 11)) else (if s < 14 then (if s < 13 then 2 else 11) else 0))) else (if s < 24 then (if s < 20 then (if s < 18 then (if s < 17 then 0 else 5) else (if s < 19 then 1 else 10)) else (if s < 22 then 0 else (if s < 23 then 7 else 0))) else (if s < 28 then (if s < 26 then (if s < 25 then 0 else 7) else (if s < 27 then 7 else 16)) else 0))) else (if s < 48 then (if s < 40 then (if s < 36 then (if s < 34 then (if s < 33 then 0 else 5) else (if s < 35 then 1 else 10)) else (if s < 38 then (if s < 37 then 0 else 6) else (if s < 39 then 6 else 0))) else (if s < 44 then (if s < 42 then (if s < 41 then 0 else 5) else 0) else (if s < 46 then (if s < 45 then 3 else 12) else 0))) else (if s < 56 then (if s < 52 then (if s < 50 then (if s < 49 then 0 else 5) else (if s < 51 then 3 else 12)) else (if s < 54 then (if s < 53 then 3 else 0) else (if s < 55 then 12 else 0))) else 0))) else (if s < 96 then (if s < 80 then (if s < 72 then (if s < 68 then (if s < 66 then (if s < 65 then 0 else 5) else (if s < 67 then 1 else 10)) else (if s < 70 then (if s < 69 then 0 else 6) else (if s < 71 then 6 else 0))) else (if s < 76 then (if s < 74 then 0 else (if s < 75 then 2 else 0)) else (if s < 78 then (if s < 77 then 2 else 0) else 0))) else (if s < 88 then (if s < 84 then (if s < 82 then (if s < 81 then 0 else 5) else (if s < 83 then 1 else 10)) else 0) else (if s < 92 then (if s < 90 then 0 else (if s < 91 then 8 else 0)) else 0))) else (if s < 112 then (if s < 104 then (if s < 100 then (if s < 98 then (if s < 97 then 0 else 5) else (if s < 99 then 1 else 10)) else (if s < 102 then (if s < 101 then 0 else 8) else (if s < 103 then 8 else 0))) else (if s < 108 then 0 else (if s < 110 then (if s < 109 then 8 else 0) else 0))) else 0))) else (if s < 192 then (if s < 160 then (if s < 144 then (if s < 136 then (if s < 132 then (if s < 130 then (if s < 129 then 0 else 5) else (if s < 131 then 1 else 10)) else (if s < 134 then (if s < 133 then 0 else 6) else (if s < 135 then 6 else 0))) else (if s < 140 then (if s < 138 then (if s < 137 then 0 else 5) else (if s < 139 then 2 else 11)) else (if s < 142 then (if s < 141 then 2 else 11) else 0))) else (if s < 152 then (if s < 148 then (if s < 146 then (if s < 145 then 0 else 5) else 0) else 0) else (if s < 156 then (if s < 154 then (if s < 153 then 0 else 7) else 0) else 0))) else (if s < 176 then (if s < 168 then (if s < 164 then (if s < 162 then (if s < 161 then 0 else 5) else (if s < 163 then 1 else 10)) else (if s < 166 then (if s < 165 then 0 else 6) else (if s < 167 then 6 else 0))) else 0) else (if s < 184 then (if s < 180 then (if s < 178 then (if s < 177 then 0 else 5) else 0) else (if s < 182 then (if s < 181 then 4 else 0) else 0)) else 0))) else (if s < 224 then (if s < 208 then (if s < 200 then (if s < 196 then (if s < 194 then (if s < 193 then 0 else 5) else (if s < 195 then 1 else 10)) else (if s < 198 then (if s < 197 then 0 else 6) else (if s < 199 then 6 else 0))) else (if s < 204 then (if s < 202 then 0 else (if s < 203 then 4 else 0)) else (if s < 206 then (if s < 205 then 4 else 0) else 0))) else (if s < 216 then (if s < 212 then (if s < 210 then (if s < 209 then 0 else 5) else 0) else 0) else (if s < 220 then (if s < 218 then (if s < 217 then 4 else 0) else 0) else 0))) else 0))) else (if s < 384 then (if s < 320 then (if s < 288 then (if s < 272 then (if s < 264 then (if s < 260 then (if s < 258 then (if s < 257 then 0 else 5) else (if s < 259 then 1 else 10)) else (if s < 262 then (if s < 261 then 0 else 6) else (if s < 263 then 6 else 0))) else (if s < 268 then (if s < 266 then (if s < 265 then 0 else 5) else (if s < 267 then 2 else 11)) else (if s < 270 then (if s < 269 then 2 else 11) else 0))) else (if s < 280 then (if s < 276 then (if s < 274 then 0 else (if s < 275 then 1 else 0)) else (if s < 278 then 0 else (if s < 279 then 7 else 0))) else (if s < 284 then (if s < 282 then 0 else (if s < 283 then 7 else 0)) else 0))) else (if s < 304 then (if s < 296 then (if s < 292 then (if s < 290 then (if s < 289 then 0 else 5) else (if s < 291 then 1 else 10)) else 0) else (if s < 300 then (if s < 298 then (if s < 297 then 0 else 5) else 0) else 0)) else (if s < 312 then (if s < 308 then (if s < 306 then 0 else (if s < 307 then 3 else 0)) else 0) else 0))) else (if s < 352 then (if s < 336 then (if s < 328 then (if s < 324 then (if s < 322 then (if s < 321 then 0 else 5) else (if s < 323 then 1 else 10)) else (if s < 326 then (if s < 325 then 0 else 6) else (if s < 327 then 6 else 0))) else (if s < 332 then (if s < 330 then 0 else (if s < 331 then 2 else 0)) else (if s < 334 then (if s < 333 then 2 else 0) else 0))) else 0) else (if s < 368 then (if s < 360 then (if s < 356 then (if s < 354 then (if s < 353 then 0 else 5) else (if s < 355 then 1 else 10)) else 0) else 0) else 0))) else (if s < 448 then (if s < 416 then (if s < 400 then (if s < 392 then (if s < 388 then (if s < 386 then (if s < 385 then 0 else 5) else (if s < 387 then 1 else 10)) else (if s < 390 then (if s < 389 then 0 else 6) else (if s < 391 then 6 else 0))) else (if s < 396 then (if s < 394 then (if s < 393 then 0 else 5) else (if s < 395 then 2 else 11)) else (if s < 398 then (if s < 397 then 2 else 11) else 0))) else 0) else (if s < 432 then (if s < 424 then (if s < 420 then (if s < 418 then (if s < 417 then 0 else 5) else (if s < 419 then 1 else 10)) else 0) else 0) else 0)) else 0))) else (if s < 768 then (if s < 640 then (if s < 576 then (if s < 544 then (if s < 528 then (if s < 520 then (if s < 516 then (if s < 514 then (if s < 513 then 0 else 5) else (if s < 515 then 1 else 10)) else (if s < 518 then (if s < 517 then 0 else 6) else (if s < 519 then 6 else 0))) else (if s < 524 then (if s < 522 then (if s < 521 then 0 else 5) else (if s < 523 then 2 else 11)) else (if s < 526 then (if s < 525 then 2 else 11) else 0))) else (if s < 536 then (if s < 532 then (if s < 530 then (if s < 529 then 0 else 5) else (if s < 531 then 1 else 10)) else (if s < 534 then 0 else (if s < 535 then 7 else 0))) else (if s < 540 then (if s < 538 then (if s < 537 then 0 else 7) else (if s < 539 then 7 else 16)) else 0))) else (if s < 560 then (if s < 552 then (if s < 548 then (if s < 546 then (if s < 545 then 0 else 5) else 0) else (if s < 550 then (if s < 549 then 0 else 6) else 0)) else (if s < 556 then (if s < 554 then (if s < 553 then 0 else 5) else 0) else (if s < 558 then (if s < 557 then 3 else 12) else 0))) else (if s < 568 then (if s < 564 then (if s < 562 then (if s < 561 then 0 else 5) else 0) else (if s < 566 then (if s < 565 then 3 else 0) else 0)) else 0))) else (if s < 608 then (if s < 592 then (if s < 584 then (if s < 580 then (if s < 578 then (if s < 577 then 0 else 5) else (if s < 579 then 1 else 10)) else (if s < 582 then (if s < 581 then 0 else 6) else (if s < 583 then 6 else 0))) else 0) else (if s < 600 then (if s < 596 then (if s < 594 then (if s < 593 then 0 else 5) else (if s < 595 then 1 else 10)) else 0) else 0)) else (if s < 624 then (if s < 616 then (if s < 612 then (if s < 610 then (if s < 609 then 0 else 5) else 0) else (if s < 614 then (if s < 613 then 0 else 8) else 0)) else 0) else 0))) else (if s < 704 then (if s < 672 then (if s < 656 then (if s < 648 then (if s < 644 then (if s < 642 then (if s < 641 then 0 else 5) else (if s < 643 then 1 else 10)) else (if s < 646 then (if s < 645 then 0 else 6) else (if s < 647 then 6 else 0))) else (if s < 652 then (if s < 650 then (if s < 649 then 0 else 5) else (if s < 651 then 2 else 11)) else (if s < 654 then (if s < 653 then 2 else 11) else 0))) else (if s < 664 then (if s < 660 then (if s < 658 then (if s < 657 then 0 else 5) else 0) else 0) else (if s < 668 then (if s < 666 then (if s < 665 then 0 else 7) else 0) else 0))) else 0) else (if s < 736 then (if s < 720 then (if s < 712 then (if s < 708 then (if s < 706 then (if s < 705 then 0 else 5) else (if s < 707 then 1 else 10)) else (if s < 710 then (if s < 709 then 0 else 6) else (if s < 711 then 6 else 0))) else 0) else (if s < 728 then (if s < 724 then (if s < 722 then (if s < 721 then 0 else 5) else 0) else 0) else 0)) else 0))) else (if s < 896 then (if s < 832 then (if s < 800 then (if s < 784 then (if s < 776 then (if s < 772 then (if s < 770 then (if s < 769 then 0 else 5) else (if s < 771 then 1 else 10)) else (if s < 774 then (if s < 773 then 0 else 6) else (if s < 775 then 6 else 0))) else (if s < 780 then (if s < 778 then (if s < 777 then 0 else 5) else (if s < 779 then 2 else 11)) else (if s < 782 then (if s < 781 then 2 else 11) else 0))) else (if s < 792 then (if s < 788 then (if s < 786 then 0 else (if s < 787 then 1 else 0)) else (if s < 790 then 0 else (if s < 791 then 7 else 0))) else (if s < 796 then (if s < 794 then 0 else (if s < 795 then 7 else 0)) else 0))) else (if s < 816 then (if s < 808 then (if s < 804 then (if s < 802 then (if s < 801 then 0 else 5) else 0) else 0) else (if s < 812 then (if s < 810 then (if s < 809 then 0 else 5) else 0) else 0)) else 0)) else (if s < 864 then (if s < 848 then (if s < 840 then (if s < 836 then (if s < 834 then (if s < 833 then 0 else 5) else (if s < 835 then 1 else 10)) else (if s < 838 then (if s < 837 then 0 else 6) else (if s < 839 then 6 else 0))) else 0) else 0) else (if s < 880 then (if s < 872 then (if s < 868 then (if s < 866 then (if s < 865 then 0 else 5) else 0) else 0) else 0) else 0))) else 0)))

def wit_beta3_5_bits : List Bool := [false, false, false, true, true, false, true, true, false]

def wit_beta3_5 : PeriodicWord := PeriodicWord.ofList wit_beta3_5_bits (by decide)

theorem beta3_5_potential_ok :
    allPow2 10 0 (checkDFlowEdge 3 5 4 9 pot_beta3_5) = true := by
  decide

theorem beta3_5_upper :
    ∀ W : PeriodicWord, IsDSafePeriodic 3 5 W → 9 * W.weight ≤ 4 * W.period := by
  intro W hsafe
  exact dflow_potential_dual_upper 3 5 4 9 (by decide) (by decide) pot_beta3_5
    (of_allPow2 beta3_5_potential_ok) W hsafe

theorem beta3_5_witness_safe : IsDSafePeriodic 3 5 wit_beta3_5 :=
  PeriodicWord.ofList_dSafe 3 5 wit_beta3_5_bits (by decide) (by decide)

theorem beta3_5_exact :
    (IsDSafePeriodic 3 5 wit_beta3_5 ∧ 9 * wit_beta3_5.weight = 4 * wit_beta3_5.period) ∧
    (∀ W : PeriodicWord, IsDSafePeriodic 3 5 W → 9 * W.weight ≤ 4 * W.period) :=
  ⟨⟨beta3_5_witness_safe, by decide⟩, beta3_5_upper⟩

def pot_beta4_1 (s : Nat) : Int :=
  (if s < 4 then (if s < 2 then (if s < 1 then 0 else 1) else (if s < 3 then 0 else 2)) else (if s < 6 then (if s < 5 then 0 else 1) else (if s < 7 then 0 else 3)))

def wit_beta4_1_bits : List Bool := [true, false, true, true]

def wit_beta4_1 : PeriodicWord := PeriodicWord.ofList wit_beta4_1_bits (by decide)

theorem beta4_1_potential_ok :
    allPow2 3 0 (checkDFlowEdge 4 1 3 4 pot_beta4_1) = true := by
  decide

theorem beta4_1_upper :
    ∀ W : PeriodicWord, IsDSafePeriodic 4 1 W → 4 * W.weight ≤ 3 * W.period := by
  intro W hsafe
  exact dflow_potential_dual_upper 4 1 3 4 (by decide) (by decide) pot_beta4_1
    (of_allPow2 beta4_1_potential_ok) W hsafe

theorem beta4_1_witness_safe : IsDSafePeriodic 4 1 wit_beta4_1 :=
  PeriodicWord.ofList_dSafe 4 1 wit_beta4_1_bits (by decide) (by decide)

theorem beta4_1_exact :
    (IsDSafePeriodic 4 1 wit_beta4_1 ∧ 4 * wit_beta4_1.weight = 3 * wit_beta4_1.period) ∧
    (∀ W : PeriodicWord, IsDSafePeriodic 4 1 W → 4 * W.weight ≤ 3 * W.period) :=
  ⟨⟨beta4_1_witness_safe, by decide⟩, beta4_1_upper⟩

def pot_beta4_2 (s : Nat) : Int :=
  (if s < 32 then (if s < 16 then (if s < 8 then (if s < 4 then (if s < 2 then (if s < 1 then 0 else 1) else (if s < 3 then 0 else 2)) else (if s < 6 then (if s < 5 then 0 else 1) else (if s < 7 then 0 else 3))) else (if s < 12 then (if s < 10 then (if s < 9 then 0 else 1) else (if s < 11 then 0 else 2)) else (if s < 14 then (if s < 13 then 0 else 1) else (if s < 15 then 1 else 0)))) else (if s < 24 then (if s < 20 then (if s < 18 then (if s < 17 then 0 else 1) else (if s < 19 then 0 else 2)) else (if s < 22 then (if s < 21 then 0 else 1) else (if s < 23 then 0 else 3))) else (if s < 28 then (if s < 26 then (if s < 25 then 0 else 1) else (if s < 27 then 0 else 3)) else (if s < 30 then (if s < 29 then 0 else 2) else 0)))) else (if s < 48 then (if s < 40 then (if s < 36 then (if s < 34 then (if s < 33 then 0 else 1) else (if s < 35 then 0 else 2)) else (if s < 38 then (if s < 37 then 0 else 1) else (if s < 39 then 0 else 3))) else (if s < 44 then (if s < 42 then (if s < 41 then 0 else 1) else (if s < 43 then 0 else 2)) else (if s < 46 then (if s < 45 then 0 else 2) else (if s < 47 then 2 else 0)))) else (if s < 56 then (if s < 52 then (if s < 50 then (if s < 49 then 0 else 1) else (if s < 51 then 0 else 2)) else (if s < 54 then (if s < 53 then 0 else 1) else (if s < 55 then 1 else 4))) else (if s < 60 then (if s < 58 then (if s < 57 then 0 else 1) else (if s < 59 then 0 else 3)) else 0))))

def wit_beta4_2_bits : List Bool := [true, true, false, true, true, true, false, false, true, true, true, false]

def wit_beta4_2 : PeriodicWord := PeriodicWord.ofList wit_beta4_2_bits (by decide)

theorem beta4_2_potential_ok :
    allPow2 6 0 (checkDFlowEdge 4 2 2 3 pot_beta4_2) = true := by
  decide

theorem beta4_2_upper :
    ∀ W : PeriodicWord, IsDSafePeriodic 4 2 W → 3 * W.weight ≤ 2 * W.period := by
  intro W hsafe
  exact dflow_potential_dual_upper 4 2 2 3 (by decide) (by decide) pot_beta4_2
    (of_allPow2 beta4_2_potential_ok) W hsafe

theorem beta4_2_witness_safe : IsDSafePeriodic 4 2 wit_beta4_2 :=
  PeriodicWord.ofList_dSafe 4 2 wit_beta4_2_bits (by decide) (by decide)

theorem beta4_2_exact :
    (IsDSafePeriodic 4 2 wit_beta4_2 ∧ 3 * wit_beta4_2.weight = 2 * wit_beta4_2.period) ∧
    (∀ W : PeriodicWord, IsDSafePeriodic 4 2 W → 3 * W.weight ≤ 2 * W.period) :=
  ⟨⟨beta4_2_witness_safe, by decide⟩, beta4_2_upper⟩

def pot_beta4_3 (s : Nat) : Int :=
  (if s < 256 then (if s < 128 then (if s < 64 then (if s < 32 then (if s < 16 then (if s < 8 then (if s < 4 then (if s < 2 then (if s < 1 then 0 else 1) else (if s < 3 then 0 else 2)) else (if s < 6 then (if s < 5 then 0 else 1) else (if s < 7 then 0 else 3))) else (if s < 12 then (if s < 10 then (if s < 9 then 0 else 1) else (if s < 11 then 0 else 2)) else (if s < 14 then (if s < 13 then 0 else 1) else (if s < 15 then 1 else 0)))) else (if s < 24 then (if s < 20 then (if s < 18 then (if s < 17 then 0 else 1) else (if s < 19 then 0 else 2)) else (if s < 22 then (if s < 21 then 0 else 1) else (if s < 23 then 0 else 3))) else (if s < 28 then (if s < 26 then (if s < 25 then 0 else 1) else (if s < 27 then 0 else 2)) else (if s < 30 then (if s < 29 then 0 else 2) else 0)))) else (if s < 48 then (if s < 40 then (if s < 36 then (if s < 34 then (if s < 33 then 0 else 1) else (if s < 35 then 0 else 2)) else (if s < 38 then (if s < 37 then 0 else 1) else (if s < 39 then 0 else 3))) else (if s < 44 then (if s < 42 then (if s < 41 then 0 else 1) else (if s < 43 then 0 else 2)) else (if s < 46 then (if s < 45 then 0 else 1) else (if s < 47 then 1 else 0)))) else (if s < 56 then (if s < 52 then (if s < 50 then (if s < 49 then 0 else 1) else (if s < 51 then 0 else 2)) else (if s < 54 then (if s < 53 then 0 else 1) else (if s < 55 then 0 else 3))) else (if s < 60 then (if s < 58 then (if s < 57 then 0 else 1) else (if s < 59 then 0 else 3)) else 0)))) else (if s < 96 then (if s < 80 then (if s < 72 then (if s < 68 then (if s < 66 then (if s < 65 then 0 else 1) else (if s < 67 then 0 else 2)) else (if s < 70 then (if s < 69 then 0 else 1) else (if s < 71 then 0 else 3))) else (if s < 76 then (if s < 74 then (if s < 73 then 0 else 1) else (if s < 75 then 0 else 2)) else (if s < 78 then (if s < 77 then 0 else 1) else (if s < 79 then 1 else 0)))) else (if s < 88 then (if s < 84 then (if s < 82 then (if s < 81 then 0 else 1) else (if s < 83 then 0 else 2)) else 0) else (if s < 92 then (if s < 90 then (if s < 89 then 0 else 1) else (if s < 91 then 0 else 2)) else 0))) else (if s < 112 then (if s < 104 then (if s < 100 then (if s < 98 then (if s < 97 then 0 else 1) else (if s < 99 then 0 else 2)) else (if s < 102 then (if s < 101 then 0 else 1) else (if s < 103 then 0 else 3))) else (if s < 108 then (if s < 106 then (if s < 105 then 0 else 1) else (if s < 107 then 0 else 2)) else (if s < 110 then (if s < 109 then 0 else 1) else (if s < 111 then 1 else 0)))) else (if s < 120 then (if s < 116 then (if s < 114 then (if s < 113 then 0 else 1) else (if s < 115 then 0 else 2)) else (if s < 118 then 0 else (if s < 119 then 1 else 0))) else 0)))) else (if s < 192 then (if s < 160 then (if s < 144 then (if s < 136 then (if s < 132 then (if s < 130 then (if s < 129 then 0 else 1) else (if s < 131 then 0 else 2)) else (if s < 134 then (if s < 133 then 0 else 1) else (if s < 135 then 0 else 3))) else (if s < 140 then (if s < 138 then (if s < 137 then 0 else 1) else (if s < 139 then 0 else 2)) else (if s < 142 then (if s < 141 then 0 else 1) else (if s < 143 then 1 else 0)))) else (if s < 152 then (if s < 148 then (if s < 146 then (if s < 145 then 0 else 1) else (if s < 147 then 0 else 2)) else (if s < 150 then (if s < 149 then 0 else 1) else (if s < 151 then 0 else 3))) else (if s < 156 then (if s < 154 then (if s < 153 then 0 else 1) else (if s < 155 then 0 else 2)) else (if s < 158 then (if s < 157 then 0 else 2) else 0)))) else (if s < 176 then (if s < 168 then (if s < 164 then (if s < 162 then (if s < 161 then 0 else 1) else (if s < 163 then 0 else 2)) else (if s < 166 then (if s < 165 then 0 else 1) else (if s < 167 then 0 else 3))) else (if s < 172 then (if s < 170 then (if s < 169 then 0 else 1) else 0) else (if s < 174 then (if s < 173 then 0 else 1) else 0))) else (if s < 184 then (if s < 180 then (if s < 178 then (if s < 177 then 0 else 1) else (if s < 179 then 0 else 2)) else (if s < 182 then (if s < 181 then 0 else 1) else (if s < 183 then 0 else 3))) else (if s < 188 then (if s < 186 then (if s < 185 then 0 else 1) else 0) else 0)))) else (if s < 224 then (if s < 208 then (if s < 200 then (if s < 196 then (if s < 194 then (if s < 193 then 0 else 1) else (if s < 195 then 0 else 2)) else (if s < 198 then (if s < 197 then 0 else 1) else (if s < 199 then 0 else 3))) else (if s < 204 then (if s < 202 then (if s < 201 then 0 else 1) else (if s < 203 then 0 else 2)) else (if s < 206 then (if s < 205 then 0 else 1) else (if s < 207 then 1 else 0)))) else (if s < 216 then (if s < 212 then (if s < 210 then (if s < 209 then 0 else 1) else (if s < 211 then 0 else 2)) else 0) else (if s < 220 then (if s < 218 then (if s < 217 then 0 else 1) else (if s < 219 then 0 else 2)) else 0))) else (if s < 240 then (if s < 232 then (if s < 228 then (if s < 226 then (if s < 225 then 0 else 1) else (if s < 227 then 0 else 2)) else (if s < 230 then (if s < 229 then 0 else 1) else (if s < 231 then 0 else 3))) else (if s < 236 then (if s < 234 then (if s < 233 then 0 else 1) else 0) else (if s < 238 then (if s < 237 then 0 else 2) else 0))) else 0)))) else (if s < 384 then (if s < 320 then (if s < 288 then (if s < 272 then (if s < 264 then (if s < 260 then (if s < 258 then (if s < 257 then 0 else 1) else (if s < 259 then 0 else 2)) else (if s < 262 then (if s < 261 then 0 else 1) else (if s < 263 then 0 else 3))) else (if s < 268 then (if s < 266 then (if s < 265 then 0 else 1) else (if s < 267 then 0 else 2)) else (if s < 270 then (if s < 269 then 0 else 1) else (if s < 271 then 1 else 0)))) else (if s < 280 then (if s < 276 then (if s < 274 then (if s < 273 then 0 else 1) else (if s < 275 then 0 else 2)) else (if s < 278 then (if s < 277 then 0 else 1) else (if s < 279 then 0 else 3))) else (if s < 284 then (if s < 282 then (if s < 281 then 0 else 1) else (if s < 283 then 0 else 2)) else (if s < 286 then (if s < 285 then 0 else 2) else 0)))) else (if s < 304 then (if s < 296 then (if s < 292 then (if s < 290 then (if s < 289 then 0 else 1) else (if s < 291 then 0 else 2)) else (if s < 294 then (if s < 293 then 0 else 1) else (if s < 295 then 0 else 3))) else (if s < 300 then (if s < 298 then (if s < 297 then 0 else 1) else (if s < 299 then 0 else 2)) else (if s < 302 then (if s < 301 then 0 else 1) else (if s < 303 then 1 else 0)))) else (if s < 312 then (if s < 308 then (if s < 306 then (if s < 305 then 0 else 1) else (if s < 307 then 0 else 2)) else (if s < 310 then (if s < 309 then 0 else 1) else (if s < 311 then 0 else 3))) else (if s < 316 then (if s < 314 then (if s < 313 then 0 else 1) else (if s < 315 then 0 else 3)) else 0)))) else (if s < 352 then (if s < 336 then (if s < 328 then (if s < 324 then (if s < 322 then (if s < 321 then 0 else 1) else (if s < 323 then 0 else 2)) else (if s < 326 then (if s < 325 then 0 else 1) else (if s < 327 then 0 else 3))) else (if s < 332 then (if s < 330 then (if s < 329 then 0 else 1) else (if s < 331 then 0 else 2)) else (if s < 334 then (if s < 333 then 0 else 1) else (if s < 335 then 1 else 0)))) else (if s < 344 then (if s < 340 then (if s < 338 then (if s < 337 then 0 else 1) else (if s < 339 then 0 else 2)) else 0) else (if s < 348 then (if s < 346 then (if s < 345 then 0 else 1) else (if s < 347 then 0 else 2)) else 0))) else (if s < 368 then (if s < 360 then (if s < 356 then (if s < 354 then (if s < 353 then 0 else 1) else (if s < 355 then 0 else 2)) else (if s < 358 then (if s < 357 then 0 else 1) else (if s < 359 then 0 else 3))) else (if s < 364 then (if s < 362 then (if s < 361 then 0 else 1) else (if s < 363 then 0 else 2)) else (if s < 366 then (if s < 365 then 0 else 1) else (if s < 367 then 2 else 0)))) else (if s < 376 then (if s < 372 then (if s < 370 then (if s < 369 then 0 else 1) else (if s < 371 then 0 else 2)) else 0) else 0)))) else (if s < 448 then (if s < 416 then (if s < 400 then (if s < 392 then (if s < 388 then (if s < 386 then (if s < 385 then 0 else 1) else (if s < 387 then 0 else 2)) else (if s < 390 then (if s < 389 then 0 else 1) else (if s < 391 then 0 else 3))) else (if s < 396 then (if s < 394 then (if s < 393 then 0 else 1) else (if s < 395 then 0 else 2)) else (if s < 398 then (if s < 397 then 0 else 1) else (if s < 399 then 1 else 0)))) else (if s < 408 then (if s < 404 then (if s < 402 then (if s < 401 then 0 else 1) else (if s < 403 then 0 else 2)) else (if s < 406 then (if s < 405 then 0 else 1) else (if s < 407 then 0 else 3))) else (if s < 412 then (if s < 410 then (if s < 409 then 0 else 1) else (if s < 411 then 0 else 2)) else (if s < 414 then (if s < 413 then 0 else 2) else 0)))) else (if s < 432 then (if s < 424 then (if s < 420 then (if s < 418 then (if s < 417 then 0 else 1) else (if s < 419 then 0 else 2)) else (if s < 422 then (if s < 421 then 0 else 1) else (if s < 423 then 0 else 3))) else (if s < 428 then (if s < 426 then (if s < 425 then 0 else 1) else 0) else (if s < 430 then (if s < 429 then 0 else 1) else 0))) else (if s < 440 then (if s < 436 then (if s < 434 then (if s < 433 then 0 else 1) else (if s < 435 then 0 else 2)) else (if s < 438 then (if s < 437 then 0 else 1) else (if s < 439 then 1 else 4))) else (if s < 444 then (if s < 442 then (if s < 441 then 0 else 1) else 0) else 0)))) else (if s < 480 then (if s < 464 then (if s < 456 then (if s < 452 then (if s < 450 then (if s < 449 then 0 else 1) else (if s < 451 then 0 else 2)) else (if s < 454 then (if s < 453 then 0 else 1) else (if s < 455 then 0 else 3))) else (if s < 460 then (if s < 458 then (if s < 457 then 0 else 1) else (if s < 459 then 0 else 2)) else (if s < 462 then (if s < 461 then 0 else 1) else (if s < 463 then 1 else 0)))) else (if s < 472 then (if s < 468 then (if s < 466 then (if s < 465 then 0 else 1) else (if s < 467 then 0 else 2)) else 0) else (if s < 476 then (if s < 474 then (if s < 473 then 0 else 1) else (if s < 475 then 0 else 3)) else 0))) else 0))))

def wit_beta4_3_bits : List Bool := [true, true, true, false, false, true, true, true, false, true, true, false]

def wit_beta4_3 : PeriodicWord := PeriodicWord.ofList wit_beta4_3_bits (by decide)

theorem beta4_3_potential_ok :
    allPow2 9 0 (checkDFlowEdge 4 3 2 3 pot_beta4_3) = true := by
  decide

theorem beta4_3_upper :
    ∀ W : PeriodicWord, IsDSafePeriodic 4 3 W → 3 * W.weight ≤ 2 * W.period := by
  intro W hsafe
  exact dflow_potential_dual_upper 4 3 2 3 (by decide) (by decide) pot_beta4_3
    (of_allPow2 beta4_3_potential_ok) W hsafe

theorem beta4_3_witness_safe : IsDSafePeriodic 4 3 wit_beta4_3 :=
  PeriodicWord.ofList_dSafe 4 3 wit_beta4_3_bits (by decide) (by decide)

theorem beta4_3_exact :
    (IsDSafePeriodic 4 3 wit_beta4_3 ∧ 3 * wit_beta4_3.weight = 2 * wit_beta4_3.period) ∧
    (∀ W : PeriodicWord, IsDSafePeriodic 4 3 W → 3 * W.weight ≤ 2 * W.period) :=
  ⟨⟨beta4_3_witness_safe, by decide⟩, beta4_3_upper⟩

def pot_beta5_1 (s : Nat) : Int :=
  (if s < 8 then (if s < 4 then (if s < 2 then (if s < 1 then 0 else 1) else (if s < 3 then 0 else 2)) else (if s < 6 then (if s < 5 then 0 else 1) else (if s < 7 then 0 else 3))) else (if s < 12 then (if s < 10 then (if s < 9 then 0 else 1) else (if s < 11 then 0 else 2)) else (if s < 14 then (if s < 13 then 0 else 1) else (if s < 15 then 0 else 4))))

def wit_beta5_1_bits : List Bool := [true, false, true, true, true]

def wit_beta5_1 : PeriodicWord := PeriodicWord.ofList wit_beta5_1_bits (by decide)

theorem beta5_1_potential_ok :
    allPow2 4 0 (checkDFlowEdge 5 1 4 5 pot_beta5_1) = true := by
  decide

theorem beta5_1_upper :
    ∀ W : PeriodicWord, IsDSafePeriodic 5 1 W → 5 * W.weight ≤ 4 * W.period := by
  intro W hsafe
  exact dflow_potential_dual_upper 5 1 4 5 (by decide) (by decide) pot_beta5_1
    (of_allPow2 beta5_1_potential_ok) W hsafe

theorem beta5_1_witness_safe : IsDSafePeriodic 5 1 wit_beta5_1 :=
  PeriodicWord.ofList_dSafe 5 1 wit_beta5_1_bits (by decide) (by decide)

theorem beta5_1_exact :
    (IsDSafePeriodic 5 1 wit_beta5_1 ∧ 5 * wit_beta5_1.weight = 4 * wit_beta5_1.period) ∧
    (∀ W : PeriodicWord, IsDSafePeriodic 5 1 W → 5 * W.weight ≤ 4 * W.period) :=
  ⟨⟨beta5_1_witness_safe, by decide⟩, beta5_1_upper⟩

def pot_beta5_2 (s : Nat) : Int :=
  (if s < 128 then (if s < 64 then (if s < 32 then (if s < 16 then (if s < 8 then (if s < 4 then (if s < 2 then (if s < 1 then 0 else 1) else (if s < 3 then 0 else 2)) else (if s < 6 then (if s < 5 then 0 else 1) else (if s < 7 then 0 else 3))) else (if s < 12 then (if s < 10 then (if s < 9 then 0 else 1) else (if s < 11 then 0 else 2)) else (if s < 14 then (if s < 13 then 0 else 1) else (if s < 15 then 0 else 4)))) else (if s < 24 then (if s < 20 then (if s < 18 then (if s < 17 then 0 else 1) else (if s < 19 then 0 else 2)) else (if s < 22 then (if s < 21 then 0 else 1) else (if s < 23 then 0 else 3))) else (if s < 28 then (if s < 26 then (if s < 25 then 0 else 1) else (if s < 27 then 0 else 2)) else (if s < 30 then (if s < 29 then 0 else 1) else 0)))) else (if s < 48 then (if s < 40 then (if s < 36 then (if s < 34 then (if s < 33 then 0 else 1) else (if s < 35 then 0 else 2)) else (if s < 38 then (if s < 37 then 0 else 1) else (if s < 39 then 0 else 3))) else (if s < 44 then (if s < 42 then (if s < 41 then 0 else 1) else (if s < 43 then 0 else 2)) else (if s < 46 then (if s < 45 then 0 else 1) else (if s < 47 then 0 else 4)))) else (if s < 56 then (if s < 52 then (if s < 50 then (if s < 49 then 0 else 1) else (if s < 51 then 0 else 2)) else (if s < 54 then (if s < 53 then 0 else 1) else (if s < 55 then 0 else 3))) else (if s < 60 then (if s < 58 then (if s < 57 then 0 else 1) else (if s < 59 then 0 else 2)) else (if s < 62 then (if s < 61 then 0 else 1) else 0))))) else (if s < 96 then (if s < 80 then (if s < 72 then (if s < 68 then (if s < 66 then (if s < 65 then 0 else 1) else (if s < 67 then 0 else 2)) else (if s < 70 then (if s < 69 then 0 else 1) else (if s < 71 then 0 else 3))) else (if s < 76 then (if s < 74 then (if s < 73 then 0 else 1) else (if s < 75 then 0 else 2)) else (if s < 78 then (if s < 77 then 0 else 1) else (if s < 79 then 0 else 4)))) else (if s < 88 then (if s < 84 then (if s < 82 then (if s < 81 then 0 else 1) else (if s < 83 then 0 else 2)) else (if s < 86 then (if s < 85 then 0 else 1) else (if s < 87 then 0 else 3))) else (if s < 92 then (if s < 90 then (if s < 89 then 0 else 1) else (if s < 91 then 0 else 2)) else (if s < 94 then (if s < 93 then 0 else 1) else 0)))) else (if s < 112 then (if s < 104 then (if s < 100 then (if s < 98 then (if s < 97 then 0 else 1) else (if s < 99 then 0 else 2)) else (if s < 102 then (if s < 101 then 0 else 1) else (if s < 103 then 0 else 3))) else (if s < 108 then (if s < 106 then (if s < 105 then 0 else 1) else (if s < 107 then 0 else 2)) else (if s < 110 then (if s < 109 then 0 else 1) else (if s < 111 then 0 else 4)))) else (if s < 120 then (if s < 116 then (if s < 114 then (if s < 113 then 0 else 1) else (if s < 115 then 0 else 2)) else (if s < 118 then (if s < 117 then 0 else 1) else (if s < 119 then 0 else 3))) else (if s < 124 then (if s < 122 then (if s < 121 then 0 else 1) else (if s < 123 then 0 else 2)) else 0))))) else (if s < 192 then (if s < 160 then (if s < 144 then (if s < 136 then (if s < 132 then (if s < 130 then (if s < 129 then 0 else 1) else (if s < 131 then 0 else 2)) else (if s < 134 then (if s < 133 then 0 else 1) else (if s < 135 then 0 else 3))) else (if s < 140 then (if s < 138 then (if s < 137 then 0 else 1) else (if s < 139 then 0 else 2)) else (if s < 142 then (if s < 141 then 0 else 1) else (if s < 143 then 0 else 4)))) else (if s < 152 then (if s < 148 then (if s < 146 then (if s < 145 then 0 else 1) else (if s < 147 then 0 else 2)) else (if s < 150 then (if s < 149 then 0 else 1) else (if s < 151 then 0 else 3))) else (if s < 156 then (if s < 154 then (if s < 153 then 0 else 1) else (if s < 155 then 0 else 2)) else (if s < 158 then (if s < 157 then 0 else 1) else 0)))) else (if s < 176 then (if s < 168 then (if s < 164 then (if s < 162 then (if s < 161 then 0 else 1) else (if s < 163 then 0 else 2)) else (if s < 166 then (if s < 165 then 0 else 1) else (if s < 167 then 0 else 3))) else (if s < 172 then (if s < 170 then (if s < 169 then 0 else 1) else (if s < 171 then 0 else 2)) else (if s < 174 then (if s < 173 then 0 else 1) else (if s < 175 then 0 else 4)))) else (if s < 184 then (if s < 180 then (if s < 178 then (if s < 177 then 0 else 1) else (if s < 179 then 0 else 2)) else (if s < 182 then (if s < 181 then 0 else 1) else (if s < 183 then 0 else 3))) else (if s < 188 then (if s < 186 then (if s < 185 then 0 else 1) else (if s < 187 then 0 else 2)) else (if s < 190 then (if s < 189 then 0 else 1) else 0))))) else (if s < 224 then (if s < 208 then (if s < 200 then (if s < 196 then (if s < 194 then (if s < 193 then 0 else 1) else (if s < 195 then 0 else 2)) else (if s < 198 then (if s < 197 then 0 else 1) else (if s < 199 then 0 else 3))) else (if s < 204 then (if s < 202 then (if s < 201 then 0 else 1) else (if s < 203 then 0 else 2)) else (if s < 206 then (if s < 205 then 0 else 1) else (if s < 207 then 0 else 4)))) else (if s < 216 then (if s < 212 then (if s < 210 then (if s < 209 then 0 else 1) else (if s < 211 then 0 else 2)) else (if s < 214 then (if s < 213 then 0 else 1) else (if s < 215 then 0 else 3))) else (if s < 220 then (if s < 218 then (if s < 217 then 0 else 1) else (if s < 219 then 0 else 2)) else (if s < 222 then (if s < 221 then 0 else 1) else 0)))) else (if s < 240 then (if s < 232 then (if s < 228 then (if s < 226 then (if s < 225 then 0 else 1) else (if s < 227 then 0 else 2)) else (if s < 230 then (if s < 229 then 0 else 1) else (if s < 231 then 0 else 3))) else (if s < 236 then (if s < 234 then (if s < 233 then 0 else 1) else (if s < 235 then 0 else 2)) else (if s < 238 then (if s < 237 then 0 else 1) else (if s < 239 then 0 else 4)))) else (if s < 248 then (if s < 244 then (if s < 242 then (if s < 241 then 0 else 1) else (if s < 243 then 0 else 2)) else (if s < 246 then (if s < 245 then 0 else 1) else (if s < 247 then 0 else 3))) else 0)))))

def wit_beta5_2_bits : List Bool := [true, true, false, true, true]

def wit_beta5_2 : PeriodicWord := PeriodicWord.ofList wit_beta5_2_bits (by decide)

theorem beta5_2_potential_ok :
    allPow2 8 0 (checkDFlowEdge 5 2 4 5 pot_beta5_2) = true := by
  decide

theorem beta5_2_upper :
    ∀ W : PeriodicWord, IsDSafePeriodic 5 2 W → 5 * W.weight ≤ 4 * W.period := by
  intro W hsafe
  exact dflow_potential_dual_upper 5 2 4 5 (by decide) (by decide) pot_beta5_2
    (of_allPow2 beta5_2_potential_ok) W hsafe

theorem beta5_2_witness_safe : IsDSafePeriodic 5 2 wit_beta5_2 :=
  PeriodicWord.ofList_dSafe 5 2 wit_beta5_2_bits (by decide) (by decide)

theorem beta5_2_exact :
    (IsDSafePeriodic 5 2 wit_beta5_2 ∧ 5 * wit_beta5_2.weight = 4 * wit_beta5_2.period) ∧
    (∀ W : PeriodicWord, IsDSafePeriodic 5 2 W → 5 * W.weight ≤ 4 * W.period) :=
  ⟨⟨beta5_2_witness_safe, by decide⟩, beta5_2_upper⟩


/-! ### Universal All-k Orbit-Direction Sparsity Gate -/

/-- **Universal All-k Orbit-Direction Sparsity Gate (Cleared-Integer Form):**
    Given ANY finite host of `M > 0` parallel cosets of length `P > 0` (e.g. `M = p^(m-1)` affine lines
    in `F_p^m` along a direction `a ≠ 0` avoiding `⋃_{j=1}^D j⁻¹ E_k(A)`), if EVERY line `L_c`
    is `(k, D)`-safe as a periodic word of period `P`, then averaging across all `M` lines yields
    an explicit `(k, D)`-safe periodic word `W` of period `P` with `M * W.weight ≥ total_size`. -/
theorem all_k_orbit_direction_gate (k D M P : Nat) (hM : 0 < M) (hP : 0 < P)
    (lines : Nat → Nat → Bool)
    (hperiodic : ∀ c t, lines c (t + P) = lines c t)
    (hsafe_all : ∀ c, c < M → ∀ t d, 0 < d → d ≤ D → ∃ j, j < k ∧ lines c (t + j * d) = false) :
    ∃ W : PeriodicWord,
      W.period = P ∧
      IsDSafePeriodic k D W ∧
      natSum M (fun c => natSum P (fun t => b2n (lines c t))) ≤ M * W.weight := by
  let f : Nat → Nat := fun c => natSum P (fun t => b2n (lines c t))
  obtain ⟨c, hcM, hge⟩ := natSum_exists_ge_avg hM f
  let W : PeriodicWord := ⟨P, hP, lines c, hperiodic c⟩
  refine ⟨W, rfl, hsafe_all c hcM, hge⟩

end Wave9Suite.AllKDFlow
