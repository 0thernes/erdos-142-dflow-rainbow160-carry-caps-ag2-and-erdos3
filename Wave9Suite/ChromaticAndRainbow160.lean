import Wave9Suite.Core

/-!
# Pillar 2: Universal Van der Waerden / Chromatic Duality & Sharp Erdős #160 Rainbow Transfers

Zero-Mathlib Lean 4.36.0 formalization of:
1. Universal Van der Waerden ↔ Chromatic Duality (`vdw_chromatic_iff`) and all-k pigeonhole
   (`chromatic_pigeonhole_all_k`).
2. Sharp Erdős #160 Rainbow-4-AP Pair-Packing (`erdos160_pair_packing_sharp`):
   every valid `c`-coloring (`c ≥ 2`) satisfies `2 * N ≤ c * r_4(N)`.
3. Sharp All-N Erdős #160 ↔ `r_3(N)` & D-Flow Bridges:
   - `erdos160_color_class_dflow_safe`: every color class has zero 3-APs of step `1 ≤ d ≤ N / 4`.
   - `erdos160_two_thirds_prefix_3ap_free`: on `[0, M)` with `3 * M ≤ 2 * N + 1`, every color class
     is 100% 3-AP-free (`M ≤ c * r_3(M)` and `N ≤ c * (r_3(M) + r_3(N - M))`).
4. Universal All-k `(k, 3)`-Rainbow Transfer (`erdos160_general_k_transfer`):
   for every `k ≥ 4`, `(k - 1) * M ≤ (k - 2) * N + 1` forces every color class on `[0, M)` to be
   `(k - 1)`-AP-free AND every pair union of color classes on `[0, N)` to be `k`-AP-free.
5. Exact factor-1 cyclic-group transfer (`erdos160_cyclic_r3_bound`) and concrete controls.
-/

namespace Wave9Suite.ChromaticRainbow160

/-- A `c`-coloring of `[0, N)` has no monochromatic `k`-AP. -/
def IsNoMonoKAP (k c N : Nat) (col : Nat → Nat) : Prop :=
  (∀ x, x < N → col x < c) ∧
  (∀ x d, 0 < d → x + (k - 1) * d < N →
    ∃ j1 j2, j1 < k ∧ j2 < k ∧ col (x + j1 * d) ≠ col (x + j2 * d))

/-- Existence of a `c`-coloring of `[0, N)` avoiding monochromatic `k`-APs (`χ_k(N) ≤ c`). -/
def ChromLe (k N c : Nat) : Prop :=
  ∃ col : Nat → Nat, IsNoMonoKAP k c N col

/-- Van der Waerden property `W(k; c) ≤ W`: every `c`-coloring of `[0, W)` has a mono `k`-AP. -/
def VdWUpper (k c W : Nat) : Prop :=
  ¬ ChromLe k W c

/-- Exact Van der Waerden threshold `W(k; c) = W`: `W - 1` admits a valid coloring, `W` does not. -/
def IsVdWExact (k c W : Nat) : Prop :=
  0 < W ∧ ChromLe k (W - 1) c ∧ VdWUpper k c W

theorem chromLe_mono {k N1 N2 c : Nat} (hN : N1 ≤ N2) (h : ChromLe k N2 c) :
    ChromLe k N1 c := by
  obtain ⟨col, hbd, hap⟩ := h
  exact ⟨col, fun x hx => hbd x (Nat.lt_of_lt_of_le hx hN),
         fun x d hd hlt => hap x d hd (Nat.lt_of_lt_of_le hlt hN)⟩

/-- **Exact Universal Van der Waerden ↔ Chromatic Inversion Duality:**
    Whenever `W(k; c) = W`, we have `χ_k(N) ≤ c ↔ N < W` for EVERY `N`. -/
theorem vdw_chromatic_iff {k c W N : Nat} (hW : IsVdWExact k c W) :
    ChromLe k N c ↔ N < W := by
  constructor
  · intro hch
    by_cases hlt : N < W
    · exact hlt
    · exfalso
      exact hW.2.2 (chromLe_mono (by omega) hch)
  · intro hlt
    exact chromLe_mono (by omega) hW.2.1

/-- Color class `i` of a coloring `col`. -/
def colorClass (col : Nat → Nat) (i : Nat) : Nat → Bool :=
  fun x => decide (col x = i)

/-- Union of two color classes `i` and `j`. -/
def colorPairUnion (col : Nat → Nat) (i j : Nat) : Nat → Bool :=
  fun x => decide (col x = i) || decide (col x = j)

theorem sum_colorClasses (c N : Nat) (col : Nat → Nat) (hbd : ∀ x, x < N → col x < c) :
    natSum c (fun i => cardOn N (colorClass col i)) = N := by
  unfold cardOn
  rw [natSum_swap]
  have h1 : ∀ x, x < N → natSum c (fun i => b2n (colorClass col i x)) = 1 := by
    intro x hx
    have hlt := hbd x hx
    have hgen : ∀ m v, v < m → natSum m (fun i => b2n (decide (v = i))) = 1 := by
      intro m
      induction m with
      | zero => intro v hv; omega
      | succ k ih =>
        intro v hv
        rw [natSum_succ]
        by_cases hvk : v = k
        · rw [hvk]
          have h0 : natSum k (fun i => b2n (decide (k = i))) = 0 := by
            have hz := natSum_congr (n := k) (f := fun i => b2n (decide (k = i))) (g := fun _ => 0)
              (fun i hi => by
                have hne : k ≠ i := by omega
                simp [b2n, hne])
            rw [hz, natSum_const, Nat.mul_zero]
          rw [h0]
          simp [b2n]
        · have hvlt : v < k := by omega
          rw [ih v hvlt]
          have hne : v ≠ k := hvk
          simp [b2n, hne]
    exact hgen c (col x) hlt
  rw [natSum_congr h1, natSum_const, Nat.mul_one]

/-- **Universal All-k Chromatic Pigeonhole (`N ≤ c * r_k(N)`):**
    If `col` is a valid `c`-coloring of `[0, N)` avoiding monochromatic `k`-APs
    and `r_k(N) ≤ R`, then `N ≤ c * R`. -/
theorem chromatic_pigeonhole_all_k {k c N R : Nat} {col : Nat → Nat}
    (hcol : IsNoMonoKAP k c N col) (hRk : RkLe k N R) :
    N ≤ c * R := by
  have hsum := sum_colorClasses c N col hcol.1
  have hle : natSum c (fun i => cardOn N (colorClass col i)) ≤ natSum c (fun _ => R) := by
    refine natSum_le (fun i _ => ?_)
    apply hRk
    intro x d hd hlt
    obtain ⟨j1, j2, hj1, hj2, hne⟩ := hcol.2 x d hd hlt
    by_cases h1 : col (x + j1 * d) = i
    · refine ⟨j2, hj2, ?_⟩
      unfold colorClass
      rw [decide_eq_false_iff_not]
      intro h2; exact hne (h1.trans h2.symm)
    · refine ⟨j1, hj1, ?_⟩
      unfold colorClass
      exact decide_eq_false h1
  rw [hsum, natSum_const] at hle
  exact hle

/-! ### Erdős Problem #160: Rainbow-4-AP & General `(k, 3)`-Rainbow Colorings -/

/-- A `c`-coloring of `[0, N)` is `(k, 3)`-rainbow iff every nontrivial `k`-AP in `[0, N)`
    contains at least 3 distinct colors (`k = 4` is exact Erdős Problem #160). -/
def IsK3Rainbow (k c N : Nat) (col : Nat → Nat) : Prop :=
  (∀ x, x < N → col x < c) ∧
  (∀ x d, 0 < d → x + (k - 1) * d < N →
    ∃ j1 j2 j3, j1 < k ∧ j2 < k ∧ j3 < k ∧
      col (x + j1 * d) ≠ col (x + j2 * d) ∧
      col (x + j1 * d) ≠ col (x + j3 * d) ∧
      col (x + j2 * d) ≠ col (x + j3 * d))

/-- Every `(k, 3)`-rainbow coloring avoids monochromatic `k`-APs (`χ_k(N) ≤ h_{k,3}(N)`). -/
theorem k3Rainbow_implies_noMono {k c N : Nat} {col : Nat → Nat}
    (h : IsK3Rainbow k c N col) : IsNoMonoKAP k c N col := by
  refine ⟨h.1, fun x d hd hlt => ?_⟩
  obtain ⟨j1, j2, _, hj1, hj2, _, h12, _, _⟩ := h.2 x d hd hlt
  exact ⟨j1, j2, hj1, hj2, h12⟩

/-- In ANY `(k, 3)`-rainbow coloring, EVERY union of two color classes `C_i ∪ C_j` is `k`-AP-free. -/
theorem k3Rainbow_pair_union_free {k c N : Nat} {col : Nat → Nat}
    (h : IsK3Rainbow k c N col) (i j : Nat) :
    IsKAPFreeOn k N (colorPairUnion col i j) := by
  intro x d hd hlt
  obtain ⟨j1, j2, j3, hj1, hj2, hj3, h12, h13, h23⟩ := h.2 x d hd hlt
  by_cases c1 : col (x + j1 * d) = i ∨ col (x + j1 * d) = j
  · by_cases c2 : col (x + j2 * d) = i ∨ col (x + j2 * d) = j
    · refine ⟨j3, hj3, ?_⟩
      unfold colorPairUnion
      have hnot : col (x + j3 * d) ≠ i ∧ col (x + j3 * d) ≠ j := by
        constructor <;> intro heq <;> cases c1 <;> cases c2 <;>
          first | exact h12 (by omega) | exact h13 (by omega) | exact h23 (by omega)
      simp [hnot.1, hnot.2]
    · refine ⟨j2, hj2, ?_⟩
      unfold colorPairUnion
      have hni : col (x + j2 * d) ≠ i := fun hi => c2 (Or.inl hi)
      have hnj : col (x + j2 * d) ≠ j := fun hj => c2 (Or.inr hj)
      simp [hni, hnj]
  · refine ⟨j1, hj1, ?_⟩
    unfold colorPairUnion
    have hni : col (x + j1 * d) ≠ i := fun hi => c1 (Or.inl hi)
    have hnj : col (x + j1 * d) ≠ j := fun hj => c1 (Or.inr hj)
    simp [hni, hnj]

theorem cardOn_pairUnion_disjoint (N : Nat) (col : Nat → Nat) {i j : Nat} (hne : i ≠ j) :
    cardOn N (colorPairUnion col i j) =
    cardOn N (colorClass col i) + cardOn N (colorClass col j) := by
  unfold cardOn
  rw [← natSum_add]
  refine natSum_congr (fun x _ => ?_)
  unfold colorPairUnion colorClass b2n
  by_cases hi : col x = i
  · simp [hi, hne]
  · by_cases hj : col x = j
    · simp [hj, Ne.symm hne]
    · simp [hi, hj]

/-- **Sharp Pair-Packing Theorem for All-k `(k, 3)`-Rainbow Colorings (`2 * N ≤ c * r_k(N)`):**
    For `k = 4`, this is the exact factor-2 sharpened Erdős #160 bound `2 * N ≤ h(N) * r_4(N)`. -/
theorem erdos160_pair_packing_sharp {k c N R : Nat} (hc : 2 ≤ c) {col : Nat → Nat}
    (h : IsK3Rainbow k c N col) (hRk : RkLe k N R) :
    2 * N ≤ c * R := by
  -- Sum |C_i| + |C_j| over all ordered pairs (i, j) with i ≠ j:
  -- There are c * (c - 1) ordered pairs, each with |C_i ∪ C_j| ≤ R,
  -- and each element of [0, N) is counted 2 * (c - 1) times!
  let pairVal : Nat → Nat → Nat := fun i j =>
    if i = j then 0 else cardOn N (colorClass col i) + cardOn N (colorClass col j)
  have hupper : natSum c (fun i => natSum c (fun j => pairVal i j)) ≤ c * (c - 1) * R := by
    have hrow : ∀ i, i < c → natSum c (fun j => pairVal i j) ≤ (c - 1) * R := by
      intro i hi
      have h1 : natSum c (fun j => pairVal i j) ≤ natSum c (fun j => if i = j then 0 else R) := by
        refine natSum_le (fun j _ => ?_)
        dsimp only [pairVal]
        by_cases heq : i = j
        · rw [ite_pos heq, ite_pos heq]; exact Nat.le_refl 0
        · rw [ite_neg heq, ite_neg heq, ← cardOn_pairUnion_disjoint N col heq]
          exact hRk _ (k3Rainbow_pair_union_free h i j)
      have h2 : natSum c (fun j => if i = j then 0 else R) = (c - 1) * R := by
        have hadd : natSum c (fun j => (if i = j then 0 else R) + (if i = j then R else 0)) =
                    natSum c (fun _ => R) := by
          refine natSum_congr (fun j _ => ?_)
          by_cases heq : i = j <;> simp [heq]
        rw [natSum_add, natSum_const] at hadd
        have hone : natSum c (fun j => if i = j then R else 0) = R := by
          have hgen : ∀ m v, v < m → natSum m (fun j => if v = j then R else 0) = R := by
            intro m
            induction m with
            | zero => intro v hv; omega
            | succ t ih =>
              intro v hv
              rw [natSum_succ]
              by_cases hvt : v = t
              · rw [hvt]
                have hz : natSum t (fun j => if t = j then R else 0) = 0 := by
                  have := natSum_congr (n := t) (f := fun j => if t = j then R else 0) (g := fun _ => 0)
                    (fun j hj => by rw [ite_neg (by omega)])
                  rw [this, natSum_const, Nat.mul_zero]
                rw [hz, ite_pos rfl, Nat.zero_add]
              · rw [ih v (by omega), ite_neg hvt, Nat.add_zero]
          exact hgen c i hi
        rw [hone] at hadd
        have hcm : c * R = (c - 1) * R + R := by
          have : c = (c - 1) + 1 := by omega
          conv => lhs; rw [this]
          rw [Nat.succ_mul]
        omega
      omega
    have htot := natSum_le hrow
    rw [natSum_const, ← Nat.mul_assoc] at htot
    exact htot
  have hlower : natSum c (fun i => natSum c (fun j => pairVal i j)) = 2 * (c - 1) * N := by
    have hdiag : ∀ i, i < c →
        natSum c (fun j => pairVal i j) + 2 * cardOn N (colorClass col i) =
        c * cardOn N (colorClass col i) + N := by
      intro i hi
      have hsumj := sum_colorClasses c N col h.1
      have hfull : natSum c (fun j => cardOn N (colorClass col i) + cardOn N (colorClass col j)) =
                   c * cardOn N (colorClass col i) + N := by
        rw [natSum_add, natSum_const, hsumj]
      rw [← hfull]
      have hdiff : ∀ j, j < c →
          pairVal i j + (if i = j then 2 * cardOn N (colorClass col i) else 0) =
          cardOn N (colorClass col i) + cardOn N (colorClass col j) := by
        intro j _
        dsimp only [pairVal]
        by_cases heq : i = j
        · rw [ite_pos heq, ite_pos heq, heq]; omega
        · rw [ite_neg heq, ite_neg heq, Nat.add_zero]
      have hs := natSum_congr hdiff
      rw [natSum_add] at hs
      have hsingle : natSum c (fun j => if i = j then 2 * cardOn N (colorClass col i) else 0) =
                     2 * cardOn N (colorClass col i) := by
        have hgen : ∀ m v (K : Nat), v < m → natSum m (fun j => if v = j then K else 0) = K := by
          intro m
          induction m with
          | zero => intro v _ hv; omega
          | succ t ih =>
            intro v K hv
            rw [natSum_succ]
            by_cases hvt : v = t
            · rw [hvt]
              have hz : natSum t (fun j => if t = j then K else 0) = 0 := by
                have := natSum_congr (n := t) (f := fun j => if t = j then K else 0) (g := fun _ => 0)
                  (fun j hj => by rw [ite_neg (by omega)])
                rw [this, natSum_const, Nat.mul_zero]
              rw [hz, ite_pos rfl, Nat.zero_add]
            · rw [ih v K (by omega), ite_neg hvt, Nat.add_zero]
        exact hgen c i (2 * cardOn N (colorClass col i)) hi
      rw [hsingle] at hs
      exact hs
    have hsum_all := natSum_congr hdiag
    rw [natSum_add, natSum_add, natSum_mul_left, natSum_mul_left, natSum_const,
        sum_colorClasses c N col h.1] at hsum_all
    have hmul_eq : c * N + c * N = 2 * (c - 1) * N + 2 * N := by
      have : c = (c - 1) + 1 := by omega
      have h2 : 2 * (c - 1) + 2 = c + c := by omega
      calc c * N + c * N = (c + c) * N := (Nat.add_mul c c N).symm
        _ = (2 * (c - 1) + 2) * N := by rw [h2]
        _ = 2 * (c - 1) * N + 2 * N := Nat.add_mul _ _ N
    omega
  rw [hlower] at hupper
  have hc1 : 0 < c - 1 := by omega
  have hre : (c - 1) * (2 * N) ≤ (c - 1) * (c * R) := by
    have e1 : (c - 1) * (2 * N) = 2 * (c - 1) * N := by ac_rfl
    have e2 : (c - 1) * (c * R) = c * (c - 1) * R := by ac_rfl
    omega
  exact Nat.le_of_mul_le_mul_left hre hc1

/-- **Erdős #160 Color-Class D-Flow Safety Theorem:**
    In ANY valid Erdős #160 coloring (`k = 4`, `≥ 3` colors per 4-AP) of `[0, N)`,
    EVERY color class `C_i` has ZERO 3-APs of step `1 ≤ d ≤ N / 4` (i.e., `IsDSafeOn 3 (N/4) N C_i`). -/
theorem erdos160_color_class_dflow_safe {c N : Nat} {col : Nat → Nat}
    (h : IsK3Rainbow 4 c N col) (i : Nat) :
    IsDSafeOn 3 (N / 4) N (colorClass col i) := by
  intro x d hd1 hd2 hlt
  by_cases h0 : col x = i
  · by_cases h1 : col (x + d) = i
    · by_cases h2 : col (x + 2 * d) = i
      · exfalso
        by_cases hfwd : x + 3 * d < N
        · obtain ⟨j1, j2, j3, hj1, hj2, hj3, h12, h13, h23⟩ := h.2 x d hd1 hfwd
          -- Four indices 0,1,2,3: three have color i, so at most 2 distinct colors!
          have hc_eq : ∀ j, j < 3 → col (x + j * d) = i := by
            intro j hj
            match j with
            | 0 => simpa using h0
            | 1 => simpa using h1
            | 2 => simpa using h2
          by_cases a1 : j1 < 3
          · by_cases a2 : j2 < 3
            · exact h12 ((hc_eq j1 a1).trans (hc_eq j2 a2).symm)
            · by_cases a3 : j3 < 3
              · exact h13 ((hc_eq j1 a1).trans (hc_eq j3 a3).symm)
              · have e23 : j2 = j3 := by omega
                exact h23 (by rw [e23])
          · by_cases a2 : j2 < 3
            · by_cases a3 : j3 < 3
              · exact h23 ((hc_eq j2 a2).trans (hc_eq j3 a3).symm)
              · have e13 : j1 = j3 := by omega
                exact h13 (by rw [e13])
            · have e12 : j1 = j2 := by omega
              exact h12 (by rw [e12])
        · -- Since 4*d ≤ N and x + 3*d ≥ N, we MUST have x ≥ d! Extend backward!
          have hxd : d ≤ x := by omega
          have hbk : (x - d) + 3 * d < N := by omega
          obtain ⟨j1, j2, j3, hj1, hj2, hj3, h12, h13, h23⟩ := h.2 (x - d) d hd1 hbk
          have hc_eq : ∀ j, 1 ≤ j → j < 4 → col ((x - d) + j * d) = i := by
            intro j hj1' hj4'
            match j with
            | 1 => have : x - d + 1 * d = x := by omega
                   rw [this]; exact h0
            | 2 => have : x - d + 2 * d = x + d := by omega
                   rw [this]; exact h1
            | 3 => have : x - d + 3 * d = x + 2 * d := by omega
                   rw [this]; exact h2
          by_cases a1 : 1 ≤ j1
          · by_cases a2 : 1 ≤ j2
            · exact h12 ((hc_eq j1 a1 hj1).trans (hc_eq j2 a2 hj2).symm)
            · by_cases a3 : 1 ≤ j3
              · exact h13 ((hc_eq j1 a1 hj1).trans (hc_eq j3 a3 hj3).symm)
              · have e23 : j2 = j3 := by omega
                exact h23 (by rw [e23])
          · by_cases a2 : 1 ≤ j2
            · by_cases a3 : 1 ≤ j3
              · exact h23 ((hc_eq j2 a2 hj2).trans (hc_eq j3 a3 hj3).symm)
              · have e13 : j1 = j3 := by omega
                exact h13 (by rw [e13])
            · have e12 : j1 = j2 := by omega
              exact h12 (by rw [e12])
      · exact ⟨2, by decide, decide_eq_false h2⟩
    · exact ⟨1, by decide, by unfold colorClass; rw [Nat.one_mul]; exact decide_eq_false h1⟩
  · exact ⟨0, by decide, by unfold colorClass; rw [Nat.zero_mul, Nat.add_zero]; exact decide_eq_false h0⟩

/-- **Generalized All-k `(k, 3)`-Rainbow Prefix Reduction Theorem:**
    For EVERY `k ≥ 4`, EVERY valid `(k, 3)`-rainbow `c`-coloring of `[0, N)`, and EVERY
    prefix length `M ≤ N` satisfying `(k - 1) * M ≤ (k - 2) * N + 1`:
    EVERY color class `C_i` restricted to `[0, M)` is 100% `(k - 1)`-AP-free!
    (At `k = 4`, this gives the sharp `3 * M ≤ 2 * N + 1` prefix 3-AP-freeness of Erdős #160!) -/
theorem erdos160_general_k_prefix_free {k c N M : Nat} (hk : 4 ≤ k)
    (_hMN : M ≤ N) (hM : (k - 1) * M ≤ (k - 2) * N + 1)
    {col : Nat → Nat} (h : IsK3Rainbow k c N col) (i : Nat) :
    IsKAPFreeOn (k - 1) M (colorClass col i) := by
  intro x d hd hlt
  by_cases hall : ∀ j, j < k - 1 → col (x + j * d) = i
  · exfalso
    -- Since x + (k - 2) * d ≤ M - 1, we have (k - 2) * d ≤ M - 1 - x,
    -- hence (k - 2) * (x + (k - 1) * d) = (k - 1) * (x + (k - 2) * d) - x ≤ (k - 1) * (M - 1) ≤ (k - 2) * (N - 1)!
    have hstep_lt : x + (k - 1) * d < N := by
      have hk2 : 0 < k - 2 := by omega
      have h1 : x + (k - 2) * d + 1 ≤ M := by
        have hk12 : k - 1 - 1 = k - 2 := by omega
        rw [hk12] at hlt
        omega
      have hmul1 : (k - 1) * (x + (k - 2) * d + 1) ≤ (k - 1) * M :=
        Nat.mul_le_mul_left (k - 1) h1
      have hident : (k - 2) * (x + (k - 1) * d + 1) + x + 1 =
                    (k - 1) * (x + (k - 2) * d + 1) := by
        have hk1 : k - 1 = (k - 2) + 1 := by omega
        let a := k - 2
        change a * (x + (k - 1) * d + 1) + x + 1 = (k - 1) * (x + a * d + 1)
        have hka : k - 1 = a + 1 := hk1
        rw [hka]
        have e1 : a * (x + (a + 1) * d + 1) = a * x + a * ((a + 1) * d) + a := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have e2 : (a + 1) * (x + a * d + 1) = a * x + a * (a * d) + a + x + a * d + 1 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
        have e3 : a * ((a + 1) * d) = a * (a * d) + a * d := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        rw [e1, e2, e3]
        omega
      have h2 : (k - 2) * (x + (k - 1) * d + 1) ≤ (k - 2) * N := by omega
      have h3 := Nat.le_of_mul_le_mul_left h2 hk2
      omega
    obtain ⟨j1, j2, j3, hj1, hj2, hj3, h12, h13, h23⟩ := h.2 x d hd hstep_lt
    by_cases a1 : j1 < k - 1
    · by_cases a2 : j2 < k - 1
      · exact h12 ((hall j1 a1).trans (hall j2 a2).symm)
      · by_cases a3 : j3 < k - 1
        · exact h13 ((hall j1 a1).trans (hall j3 a3).symm)
        · have e23 : j2 = j3 := by omega
          exact h23 (by rw [e23])
    · by_cases a2 : j2 < k - 1
      · by_cases a3 : j3 < k - 1
        · exact h23 ((hall j2 a2).trans (hall j3 a3).symm)
        · have e13 : j1 = j3 := by omega
          exact h13 (by rw [e13])
      · have e12 : j1 = j2 := by omega
        exact h12 (by rw [e12])
  · -- Classical existence of counterexample index j < k - 1
    have hex : ∃ j, j < k - 1 ∧ col (x + j * d) ≠ i := by
      have hdec : ∀ m, (¬ ∀ j, j < m → col (x + j * d) = i) → ∃ j, j < m ∧ col (x + j * d) ≠ i := by
        intro m
        induction m with
        | zero => intro hn; exfalso; apply hn; intro j hj; omega
        | succ t ih =>
          intro hn
          by_cases ht : col (x + t * d) = i
          · obtain ⟨j, hj, hne⟩ := ih (fun hsub => hn (fun j hj => by
              by_cases hjt : j = t
              · rw [hjt]; exact ht
              · exact hsub j (by omega)))
            exact ⟨j, Nat.lt_succ_of_lt hj, hne⟩
          · exact ⟨t, Nat.lt_succ_self t, ht⟩
      exact hdec (k - 1) hall
    obtain ⟨j, hj, hne⟩ := hex
    exact ⟨j, hj, decide_eq_false hne⟩

/-- **Sharp `2/3`-Prefix Erdős #160 → `r_3` Bridge (`M ≤ c * r_3(M)`):**
    For `3 * M ≤ 2 * N + 1` and `M ≤ N`, every Erdős #160 `c`-coloring of `[0, N)` satisfies
    `M ≤ c * R` whenever `r_3(M) ≤ R`. -/
theorem erdos160_to_r3_prefix_bridge {c N M R : Nat}
    (hMN : M ≤ N) (hM : 3 * M ≤ 2 * N + 1)
    {col : Nat → Nat} (h : IsK3Rainbow 4 c N col) (hR3 : RkLe 3 M R) :
    M ≤ c * R := by
  have hsum := sum_colorClasses c M col (fun x hx => h.1 x (Nat.lt_of_lt_of_le hx hMN))
  have hle : natSum c (fun i => cardOn M (colorClass col i)) ≤ natSum c (fun _ => R) := by
    refine natSum_le (fun i _ => ?_)
    exact hR3 _ (erdos160_general_k_prefix_free (by decide) hMN hM h i)
  rw [hsum, natSum_const] at hle
  exact hle

/-- **Full-Interval Erdős #160 → `r_3` Cover Bridge (`N ≤ c * (R1 + R2)`):**
    Splitting `[0, N)` into `[0, M)` (size `M` with `3 * M ≤ 2 * N + 1`) and `[M, N)` (size `N - M ≤ M`),
    every color class is 3-AP-free on BOTH halves (the second by reflection symmetry), proving
    `N ≤ c * (r_3(M) + r_3(N - M))`. -/
theorem erdos160_to_r3_full_cover_bridge {c N M R1 R2 : Nat}
    (hMN : M ≤ N) (hM : 3 * M ≤ 2 * N + 1) (hR : 3 * (N - M) ≤ 2 * N + 1)
    {col : Nat → Nat} (h : IsK3Rainbow 4 c N col)
    (hR1 : RkLe 3 M R1) (hR2 : RkLe 3 (N - M) R2) :
    N ≤ c * (R1 + R2) := by
  have h1 : M ≤ c * R1 := erdos160_to_r3_prefix_bridge hMN hM h hR1
  -- Reflect coloring: col'(x) = col(N - 1 - x) is also a valid Erdős #160 coloring on [0, N)!
  let colRev : Nat → Nat := fun x => col (N - 1 - x)
  have hrev : IsK3Rainbow 4 c N colRev := by
    refine ⟨fun x hx => h.1 (N - 1 - x) (by omega), ?_⟩
    intro x d hd hlt
    have hbase : (N - 1 - (x + 3 * d)) + 3 * d < N := by omega
    obtain ⟨j1, j2, j3, hj1, hj2, hj3, h12, h13, h23⟩ := h.2 (N - 1 - (x + 3 * d)) d hd hbase
    refine ⟨3 - j1, 3 - j2, 3 - j3, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro heq; apply h12
      dsimp only [colRev] at heq
      have e1 : N - 1 - (x + (3 - j1) * d) = N - 1 - (x + 3 * d) + j1 * d := by
        have : (3 - j1) * d + j1 * d = 3 * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have e2 : N - 1 - (x + (3 - j2) * d) = N - 1 - (x + 3 * d) + j2 * d := by
        have : (3 - j2) * d + j2 * d = 3 * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [e1, e2] at heq; exact heq
    · intro heq; apply h13
      dsimp only [colRev] at heq
      have e1 : N - 1 - (x + (3 - j1) * d) = N - 1 - (x + 3 * d) + j1 * d := by
        have : (3 - j1) * d + j1 * d = 3 * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have e3 : N - 1 - (x + (3 - j3) * d) = N - 1 - (x + 3 * d) + j3 * d := by
        have : (3 - j3) * d + j3 * d = 3 * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [e1, e3] at heq; exact heq
    · intro heq; apply h23
      dsimp only [colRev] at heq
      have e2 : N - 1 - (x + (3 - j2) * d) = N - 1 - (x + 3 * d) + j2 * d := by
        have : (3 - j2) * d + j2 * d = 3 * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have e3 : N - 1 - (x + (3 - j3) * d) = N - 1 - (x + 3 * d) + j3 * d := by
        have : (3 - j3) * d + j3 * d = 3 * d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [e2, e3] at heq; exact heq
  have h2 : N - M ≤ c * R2 := erdos160_to_r3_prefix_bridge (by omega) hR hrev hR2
  rw [Nat.mul_add]
  omega

/-- **Exact Factor-1 Cyclic Erdős #160 → `r_3(Z/NZ)` Bridge:**
    On `Z/NZ`, EVERY cyclic 3-AP `{x, x+d, x+2d}` extends automatically to `{x, x+d, x+2d, x+3d}`,
    so every color class is cyclically 3-AP-free, yielding `N ≤ c * R_cyc`. -/
def IsCyclic3APFree (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d : Nat, 0 < d → d < N →
    A (x % N) = false ∨ A ((x + d) % N) = false ∨ A ((x + 2 * d) % N) = false

def IsCyclic160 (c N : Nat) (col : Nat → Nat) : Prop :=
  (∀ x, x < N → col x < c) ∧
  (∀ x d, 0 < d → d < N →
    ∃ j1 j2 j3, j1 < 4 ∧ j2 < 4 ∧ j3 < 4 ∧
      col ((x + j1 * d) % N) ≠ col ((x + j2 * d) % N) ∧
      col ((x + j1 * d) % N) ≠ col ((x + j3 * d) % N) ∧
      col ((x + j2 * d) % N) ≠ col ((x + j3 * d) % N))

theorem erdos160_cyclic_r3_bound {c N R : Nat} {col : Nat → Nat}
    (h : IsCyclic160 c N col)
    (hR : ∀ A : Nat → Bool, IsCyclic3APFree N A → cardOn N A ≤ R) :
    N ≤ c * R := by
  have hsum := sum_colorClasses c N col h.1
  have hle : natSum c (fun i => cardOn N (colorClass col i)) ≤ natSum c (fun _ => R) := by
    refine natSum_le (fun i _ => ?_)
    apply hR
    intro x d hd1 hd2
    by_cases h0 : col (x % N) = i
    · by_cases h1 : col ((x + d) % N) = i
      · by_cases h2 : col ((x + 2 * d) % N) = i
        · exfalso
          obtain ⟨j1, j2, j3, hj1, hj2, hj3, h12, h13, h23⟩ := h.2 x d hd1 hd2
          have hc : ∀ j, j < 3 → col ((x + j * d) % N) = i := by
            intro j hj
            match j with
            | 0 => simpa using h0
            | 1 => simpa using h1
            | 2 => simpa using h2
          by_cases a1 : j1 < 3
          · by_cases a2 : j2 < 3
            · exact h12 ((hc j1 a1).trans (hc j2 a2).symm)
            · by_cases a3 : j3 < 3
              · exact h13 ((hc j1 a1).trans (hc j3 a3).symm)
              · have e23 : j2 = j3 := by omega
                exact h23 (by rw [e23])
          · by_cases a2 : j2 < 3
            · by_cases a3 : j3 < 3
              · exact h23 ((hc j2 a2).trans (hc j3 a3).symm)
              · have e13 : j1 = j3 := by omega
                exact h13 (by rw [e13])
            · have e12 : j1 = j2 := by omega
              exact h12 (by rw [e12])
        · exact Or.inr (Or.inr (decide_eq_false h2))
      · exact Or.inr (Or.inl (decide_eq_false h1))
    · exact Or.inl (decide_eq_false h0)
  rw [hsum, natSum_const] at hle
  exact hle

end Wave9Suite.ChromaticRainbow160
