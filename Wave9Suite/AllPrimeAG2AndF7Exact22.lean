import Wave9Suite.Core

/-!
# Pillar 4: Universal All-Prime `AG(2, p)` `(p - 2)`-AP Arc Equivalence & Complete Pure-Kernel `r_5(F_7^2) = 22`

Zero-Mathlib Lean 4.36.0 formalization of:
1. Universal All-Prime `(p - 2)`-AP ↔ `(k, p - 3)`-Arc Equivalence (`all_prime_p_minus_2_ap_iff_arc`):
   for every prime `p ≥ 5`, every subset of `F_p` of size `≥ p - 2` contains a `(p - 2)`-AP,
   so `A ⊆ F_p^2` is `(p - 2)`-AP-free iff every affine line meets `A` in at most `p - 3` points.
2. Universal All-Prime `AG(2, p)` Point-Pencil Ceiling (`all_prime_ag2_upper`):
   for every prime `p ≥ 5`, `r_{p-2}(F_p^2) ≤ 1 + (p + 1) * (p - 4) = p^2 - 3p - 3`.
3. Exact Pure-Kernel `r_3(F_5^2) = 6` (`r3_F5_sq_exact_6`):
   explicit 6-point anisotropic conic `x^2 - 2 y^2 ≡ 1 (mod 5)` + odd-parity upper bound.
4. Complete Pure-Kernel Proof of `r_5(F_7^2) = 22` (`r5_F7_sq_exact_22`):
   - Lower bound: explicit 22-point `(22, 4)`-arc witness directly verified 5-AP-free in `F_7^2`.
   - Upper bound: elementary affine-geometry double-counting proof from the literal definition
     of `IsKAPFreeFp2 5 7` (`0` search, `0` `native_decide`, `0` custom axioms).
-/

namespace Wave9Suite.AllPrimeAG2

/-- Self-contained primality (Euclid's lemma form). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

theorem isPrime_not_dvd_mul {p a b : Nat} (hp : IsPrime p)
    (ha1 : 0 < a) (ha2 : a < p) (hb1 : 0 < b) (hb2 : b < p) :
    ¬ (p ∣ a * b) := by
  intro hdvd
  cases hp.2 a b hdvd with
  | inl ha => exact absurd (Nat.le_of_dvd ha1 ha) (by omega)
  | inr hb => exact absurd (Nat.le_of_dvd hb1 hb) (by omega)

theorem isPrime_5 : IsPrime 5 := by
  refine ⟨by decide, fun a b h => ?_⟩
  have hmod : (a % 5) * (b % 5) % 5 = 0 := by
    rw [← Nat.mul_mod]
    exact Nat.mod_eq_zero_of_dvd h
  have hcases : ∀ x y : Fin 5, (x.val * y.val) % 5 = 0 → x.val = 0 ∨ y.val = 0 := by decide
  cases hcases ⟨a % 5, Nat.mod_lt a (by decide)⟩ ⟨b % 5, Nat.mod_lt b (by decide)⟩ hmod with
  | inl ha => exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
  | inr hb => exact Or.inr (Nat.dvd_of_mod_eq_zero hb)

theorem isPrime_7 : IsPrime 7 := by
  refine ⟨by decide, fun a b h => ?_⟩
  have hmod : (a % 7) * (b % 7) % 7 = 0 := by
    rw [← Nat.mul_mod]
    exact Nat.mod_eq_zero_of_dvd h
  have hcases : ∀ x y : Fin 7, (x.val * y.val) % 7 = 0 → x.val = 0 ∨ y.val = 0 := by decide
  cases hcases ⟨a % 7, Nat.mod_lt a (by decide)⟩ ⟨b % 7, Nat.mod_lt b (by decide)⟩ hmod with
  | inl ha => exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
  | inr hb => exact Or.inr (Nat.dvd_of_mod_eq_zero hb)

/-- Counting false entries vs true entries on `[0, p)`. -/
theorem cardOn_complement (p : Nat) (S : Nat → Bool) :
    cardOn p S + cardOn p (fun x => !S x) = p := by
  unfold cardOn
  rw [← natSum_add]
  have h1 : ∀ i, i < p → b2n (S i) + b2n (!S i) = 1 := by
    intro i _; unfold b2n; cases S i <;> decide
  rw [natSum_congr h1, natSum_const, Nat.mul_one]

theorem cardOn_eq_zero_implies_false {n : Nat} {F : Nat → Bool}
    (h0 : cardOn n F = 0) : ∀ x, x < n → F x = false := by
  induction n with
  | zero => intro x hx; omega
  | succ m ih =>
    unfold cardOn at h0
    rw [natSum_succ] at h0
    have hm : cardOn m F = 0 := by unfold cardOn; omega
    have hlast : F m = false := by
      unfold b2n at h0; cases hfm : F m <;> simp [hfm] at h0 ⊢
    intro x hx
    by_cases hxm : x = m
    · rw [hxm]; exact hlast
    · exact ih hm x (by omega)

theorem exists_false_of_cardOn_lt {n : Nat} {S : Nat → Bool}
    (hlt : cardOn n S < n) : ∃ x, x < n ∧ S x = false := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold cardOn at hlt
    rw [natSum_succ] at hlt
    cases hsm : S m
    · exact ⟨m, Nat.lt_succ_self m, hsm⟩
    · rw [hsm] at hlt
      have hb1 : b2n true = 1 := rfl
      rw [hb1] at hlt
      have hltm : cardOn m S < m := by unfold cardOn; omega
      obtain ⟨x, hx, hfx⟩ := ih hltm
      exact ⟨x, Nat.lt_succ_of_lt hx, hfx⟩

theorem exists_true_of_cardOn_pos {n : Nat} {S : Nat → Bool}
    (hpos : 0 < cardOn n S) : ∃ x, x < n ∧ S x = true := by
  induction n with
  | zero => simp [cardOn, natSum] at hpos
  | succ m ih =>
    unfold cardOn at hpos
    rw [natSum_succ] at hpos
    cases hsm : S m
    · rw [hsm] at hpos
      have hb0 : b2n false = 0 := rfl
      rw [hb0] at hpos
      have hm : 0 < cardOn m S := by unfold cardOn; omega
      obtain ⟨x, hx, htx⟩ := ih hm
      exact ⟨x, Nat.lt_succ_of_lt hx, htx⟩
    · exact ⟨m, Nat.lt_succ_self m, hsm⟩

theorem exists_one_covering_of_card_le_one (n : Nat) (F : Nat → Bool)
    (hcard : cardOn n F ≤ 1) :
    ∃ a : Nat, (0 < n → a < n) ∧ ∀ x, x < n → F x = true → x = a := by
  induction n with
  | zero => exact ⟨0, fun h => absurd h (Nat.lt_irrefl 0), fun x hx => absurd hx (Nat.not_lt_zero _)⟩
  | succ m ih =>
    unfold cardOn at hcard
    rw [natSum_succ] at hcard
    cases hfm : F m
    · rw [hfm] at hcard
      have hb0 : b2n false = 0 := rfl
      rw [hb0] at hcard
      have hm : cardOn m F ≤ 1 := by unfold cardOn; omega
      obtain ⟨a, ha_lt, ha_cov⟩ := ih hm
      refine ⟨if m = 0 then 0 else a, ?_, ?_⟩
      · intro _
        by_cases hm0 : m = 0
        · rw [ite_pos hm0]; omega
        · rw [ite_neg hm0]; have := ha_lt (by omega); omega
      · intro x hx hfx
        have hxm : x ≠ m := by intro heq; rw [heq, hfm] at hfx; cases hfx
        have hxlt : x < m := by omega
        have hm0 : m ≠ 0 := by omega
        rw [ite_neg hm0]
        exact ha_cov x hxlt hfx
    · rw [hfm] at hcard
      have hb1 : b2n true = 1 := rfl
      rw [hb1] at hcard
      have hm0 : cardOn m F = 0 := by unfold cardOn; omega
      have hall := cardOn_eq_zero_implies_false hm0
      refine ⟨m, fun _ => Nat.lt_succ_self m, ?_⟩
      intro x hx hfx
      by_cases hxm : x = m
      · exact hxm
      · have := hall x (by omega); rw [this] at hfx; cases hfx

theorem exists_two_covering_of_card_le_two (n : Nat) (F : Nat → Bool)
    (hcard : cardOn n F ≤ 2) :
    ∃ a b : Nat, (0 < n → a < n ∧ b < n) ∧
      ∀ x, x < n → F x = true → x = a ∨ x = b := by
  induction n with
  | zero =>
    exact ⟨0, 0, fun h => absurd h (Nat.lt_irrefl 0),
           fun x hx => absurd hx (Nat.not_lt_zero _)⟩
  | succ m ih =>
    unfold cardOn at hcard
    rw [natSum_succ] at hcard
    cases hfm : F m
    · rw [hfm] at hcard
      have hb0 : b2n false = 0 := rfl
      rw [hb0] at hcard
      have hm : cardOn m F ≤ 2 := by unfold cardOn; omega
      obtain ⟨a, b, hab_lt, hab_cov⟩ := ih hm
      refine ⟨if m = 0 then 0 else a, if m = 0 then 0 else b, ?_, ?_⟩
      · intro _
        by_cases hm0 : m = 0
        · rw [ite_pos hm0, ite_pos hm0]; omega
        · rw [ite_neg hm0, ite_neg hm0]; have := hab_lt (by omega); omega
      · intro x hx hfx
        have hxm : x ≠ m := by intro heq; rw [heq, hfm] at hfx; cases hfx
        have hxlt : x < m := by omega
        have hm0 : m ≠ 0 := by omega
        rw [ite_neg hm0, ite_neg hm0]
        exact hab_cov x hxlt hfx
    · rw [hfm] at hcard
      have hb1 : b2n true = 1 := rfl
      rw [hb1] at hcard
      have hm1 : cardOn m F ≤ 1 := by unfold cardOn; omega
      obtain ⟨a, ha_lt, ha_cov⟩ := exists_one_covering_of_card_le_one m F hm1
      refine ⟨if m = 0 then 0 else a, m, ?_, ?_⟩
      · intro _
        constructor
        · by_cases hm0 : m = 0
          · rw [ite_pos hm0]; omega
          · rw [ite_neg hm0]; have := ha_lt (by omega); omega
        · exact Nat.lt_succ_self m
      · intro x hx hfx
        by_cases hxm : x = m
        · exact Or.inr hxm
        · have hxlt : x < m := by omega
          have hm0 : m ≠ 0 := by omega
          rw [ite_neg hm0]
          exact Or.inl (ha_cov x hxlt hfx)

/-! ### Part 1: Universal All-Prime 1D `(p - 2)`-AP Lemma and 2D Arc Equivalence -/

theorem dvd_of_add_mod_eq {p a m : Nat} (_ha : a < p) (heq : (a + m) % p = a) : p ∣ m := by
  have h1 := Nat.div_add_mod (a + m) p
  rw [heq] at h1
  have hm : m = p * ((a + m) / p) := by omega
  exact ⟨(a + m) / p, hm⟩

/-- A subset `S` of `F_p` (`{0, ..., p - 1}`) is `k`-AP-free iff no nontrivial `k`-AP lies in `S`. -/
def IsKAPFreeFp (k p : Nat) (S : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → d < p → ∃ j : Nat, j < k ∧ S ((a + j * d) % p) = false

/-- **Universal All-Prime 1D `(p - 2)`-AP Threshold:**
    For EVERY prime `p ≥ 5`, every `(p - 2)`-AP-free subset of `F_p` has size at most `p - 3`. -/
theorem all_prime_fp_p_minus_2_ap_le {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (S : Nat → Bool) (hfree : IsKAPFreeFp (p - 2) p S) :
    cardOn p S ≤ p - 3 := by
  by_cases hle : cardOn p S ≤ p - 3
  · exact hle
  · exfalso
    have hcomp : cardOn p (fun x => !S x) ≤ 2 := by
      have := cardOn_complement p S; omega
    obtain ⟨a, b, hab_lt, hab_cov⟩ := exists_two_covering_of_card_le_two p (fun x => !S x) hcomp
    have ⟨ha, hb⟩ := hab_lt (by omega)
    have hmiss : ∀ x, x < p → S x = false → x = a ∨ x = b := by
      intro x hx hfx
      exact hab_cov x hx (by simp [hfx])
    by_cases hab : a = b
    · -- Only 1 missing point `a`: `(a + 1, a + 2, ..., a + p - 2) mod p` is a `(p - 2)`-AP in `S`!
      obtain ⟨j, hj, hfj⟩ := hfree ((a + 1) % p) 1 (by omega) (by omega)
      have hmod_eq : ((a + 1) % p + j * 1) % p = (a + (j + 1)) % p := by
        rw [Nat.mul_one, Nat.mod_add_mod]
        congr 1; omega
      rw [hmod_eq] at hfj
      have hlt : (a + (j + 1)) % p < p := Nat.mod_lt _ (by omega)
      have hEqA : (a + (j + 1)) % p = a := by
        cases hmiss _ hlt hfj with
        | inl h => exact h
        | inr h => rw [← hab] at h; exact h
      have hdvd : p ∣ j + 1 := dvd_of_add_mod_eq ha hEqA
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · -- Two distinct missing points `a ≠ b`: step `d = (b + p - a) % p` maps `a ↦ b`,
      -- so `(a + 2d, a + 3d, ..., a + (p-1)d) mod p` avoids BOTH `a` and `b`!
      let d : Nat := (b + p - a) % p
      have hd_pos : 0 < d := by
        dsimp only [d]
        by_cases hba : a < b
        · have : b + p - a = (b - a) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · have : b + p - a < p := by omega
          rw [Nat.mod_eq_of_lt this]; omega
      have hd_lt : d < p := Nat.mod_lt _ (by omega)
      have hab_step : (a + d) % p = b := by
        dsimp only [d]
        rw [Nat.add_mod_mod]
        have : a + (b + p - a) = b + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      obtain ⟨j, hj, hfj⟩ := hfree ((a + 2 * d) % p) d hd_pos hd_lt
      have hmod_eq : ((a + 2 * d) % p + j * d) % p = (a + (j + 2) * d) % p := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
        congr 1; congr 1
        rw [Nat.add_mul]; omega
      rw [hmod_eq] at hfj
      have hlt : (a + (j + 2) * d) % p < p := Nat.mod_lt _ (by omega)
      cases hmiss _ hlt hfj with
      | inl heqA =>
        have hdvd : p ∣ (j + 2) * d := dvd_of_add_mod_eq ha heqA
        exact isPrime_not_dvd_mul hp (by omega) (by omega) hd_pos hd_lt hdvd
      | inr heqB =>
        have hstepB : (b + (j + 1) * d) % p = b := by
          have h1 : (b + (j + 1) * d) % p = (a + (j + 2) * d) % p := by
            rw [← hab_step, Nat.mod_add_mod, Nat.add_assoc]
            have hmul : d + (j + 1) * d = (j + 2) * d := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
            rw [hmul]
          exact h1.trans heqB
        have hdvd : p ∣ (j + 1) * d := dvd_of_add_mod_eq hb hstepB
        exact isPrime_not_dvd_mul hp (by omega) (by omega) hd_pos hd_lt hdvd

/-- A subset `A` of `F_p^2` is `k`-AP-free iff every nontrivial affine line progression of length `k`
    leaves `A`. -/
def IsKAPFreeFp2 (k p : Nat) (A : Nat → Nat → Bool) : Prop :=
  ∀ x y dx dy : Nat, (dx % p ≠ 0 ∨ dy % p ≠ 0) →
    ∃ j : Nat, j < k ∧ A ((x + j * dx) % p) ((y + j * dy) % p) = false

/-- Number of points of `A` on the affine line `(x, y) + t*(dx, dy)` in `F_p^2`. -/
def lineCardFp2 (p : Nat) (A : Nat → Nat → Bool) (x y dx dy : Nat) : Nat :=
  natSum p (fun t => b2n (A ((x + t * dx) % p) ((y + t * dy) % p)))

/-- `A ⊆ F_p^2` is a `(*, m)`-arc iff every affine line meets `A` in at most `m` points. -/
def IsArcFp2 (p m : Nat) (A : Nat → Nat → Bool) : Prop :=
  ∀ x y dx dy : Nat, (dx % p ≠ 0 ∨ dy % p ≠ 0) → lineCardFp2 p A x y dx dy ≤ m

/-- Total cardinality of `A` in `F_p^2 = {0, ..., p - 1}^2`. -/
def cardFp2 (p : Nat) (A : Nat → Nat → Bool) : Nat :=
  natSum p (fun x => natSum p (fun y => b2n (A x y)))

/-- **Universal All-Prime `(p - 2)`-AP ↔ `(k, p - 3)`-Arc Equivalence (`AG(2, p)`):**
    For EVERY prime `p ≥ 5` and EVERY `A ⊆ F_p^2`, `A` is `(p - 2)`-AP-free if and only if
    every affine line in `AG(2, p)` meets `A` in at most `p - 3` points. -/
theorem all_prime_p_minus_2_ap_iff_arc {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (A : Nat → Nat → Bool) :
    IsKAPFreeFp2 (p - 2) p A ↔ IsArcFp2 p (p - 3) A := by
  constructor
  · intro hfree x y dx dy hdir
    let S : Nat → Bool := fun t => A ((x + t * dx) % p) ((y + t * dy) % p)
    have hS : IsKAPFreeFp (p - 2) p S := by
      intro a d hd1 hd2
      have hdir' : (d * dx) % p ≠ 0 ∨ (d * dy) % p ≠ 0 := by
        cases hdir with
        | inl hdx =>
          left
          intro hz
          have hdvd : p ∣ d * (dx % p) := by
            apply Nat.dvd_of_mod_eq_zero
            rw [Nat.mul_mod_mod]; exact hz
          exact isPrime_not_dvd_mul hp hd1 hd2 (by omega) (Nat.mod_lt dx (by omega)) hdvd
        | inr hdy =>
          right
          intro hz
          have hdvd : p ∣ d * (dy % p) := by
            apply Nat.dvd_of_mod_eq_zero
            rw [Nat.mul_mod_mod]; exact hz
          exact isPrime_not_dvd_mul hp hd1 hd2 (by omega) (Nat.mod_lt dy (by omega)) hdvd
      obtain ⟨j, hj, hfj⟩ := hfree (x + a * dx) (y + a * dy) (d * dx) (d * dy) hdir'
      refine ⟨j, hj, ?_⟩
      dsimp only [S]
      have ex : (x + a * dx + j * (d * dx)) % p = (x + ((a + j * d) % p) * dx) % p := by
        have h1 : (x + ((a + j * d) % p) * dx) % p = (x + (a + j * d) * dx) % p := by
          rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
        rw [h1]
        congr 1
        rw [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc]
      have ey : (y + a * dy + j * (d * dy)) % p = (y + ((a + j * d) % p) * dy) % p := by
        have h1 : (y + ((a + j * d) % p) * dy) % p = (y + (a + j * d) * dy) % p := by
          rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
        rw [h1]
        congr 1
        rw [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc]
      rw [← ex, ← ey]
      exact hfj
    exact all_prime_fp_p_minus_2_ap_le hp hp5 S hS
  · intro harc x y dx dy hdir
    have hline : lineCardFp2 p A x y dx dy ≤ p - 3 := harc x y dx dy hdir
    let S : Nat → Bool := fun j => A ((x + j * dx) % p) ((y + j * dy) % p)
    have hsub : cardOn (p - 2) S ≤ lineCardFp2 p A x y dx dy := by
      unfold cardOn lineCardFp2
      have hsplit : p = (p - 2) + 2 := by omega
      have hsum_eq : natSum p (fun t => b2n (S t)) =
                     natSum (p - 2) (fun t => b2n (S t)) + natSum 2 (fun i => b2n (S (p - 2 + i))) := by
        conv => lhs; arg 1; rw [hsplit]
        exact natSum_split (p - 2) 2 _
      change natSum (p - 2) (fun t => b2n (S t)) ≤ natSum p (fun t => b2n (S t))
      rw [hsum_eq]
      exact Nat.le_add_right _ _
    have hlt : cardOn (p - 2) S < p - 2 := by omega
    exact exists_false_of_cardOn_lt hlt

/-! ### Part 2: Injection Reindexing via `natSum_swap` & Universal All-Prime `AG(2, p)` Ceiling -/

theorem natSum_indicator_le_one_of_inj {n : Nat} {g : Nat → Nat}
    (hinj : ∀ a b, a < n → b < n → g a = g b → a = b) (y : Nat) :
    natSum n (fun s => if g s = y then 1 else 0) ≤ 1 := by
  have hgen : ∀ m, m ≤ n → natSum m (fun s => if g s = y then 1 else 0) ≤ 1 := by
    intro m
    induction m with
    | zero => intro _; simp [natSum]
    | succ k ih =>
      intro hkn
      rw [natSum_succ]
      by_cases hk : g k = y
      · rw [ite_pos hk]
        have hz : natSum k (fun s => if g s = y then 1 else 0) = 0 := by
          have := natSum_congr (n := k) (f := fun s => if g s = y then 1 else 0) (g := fun _ => 0)
            (fun s hs => by
              have hne : g s ≠ y := by
                intro hgs
                have heq := hinj s k (by omega) (by omega) (hgs.trans hk.symm)
                omega
              rw [ite_neg hne])
          rw [this, natSum_const, Nat.mul_zero]
        rw [hz]; omega
      · rw [ite_neg hk, Nat.add_zero]
        exact ih (by omega)
  exact hgen n (Nat.le_refl n)

theorem eq_one_of_le_one_and_sum_eq {n : Nat} {c : Nat → Nat}
    (hle : ∀ i, i < n → c i ≤ 1) (hsum : natSum n c = n) :
    ∀ i, i < n → c i = 1 := by
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [natSum_succ] at hsum
    have hrest : natSum m c ≤ m := by
      have := natSum_le (n := m) (f := c) (g := fun _ => 1) (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      rw [natSum_const, Nat.mul_one] at this
      exact this
    have hcm : c m ≤ 1 := hle m (Nat.lt_succ_self m)
    have hcm1 : c m = 1 := by omega
    have hrest1 : natSum m c = m := by omega
    intro i hi
    by_cases him : i = m
    · rw [him]; exact hcm1
    · exact ih (fun j hj => hle j (Nat.lt_succ_of_lt hj)) hrest1 i (by omega)

theorem natSum_eq_single {n v : Nat} (hv : v < n) (K : Nat) :
    natSum n (fun y => if v = y then K else 0) = K := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [natSum_succ]
    by_cases hvm : v = m
    · rw [hvm, ite_pos rfl]
      have hz : natSum m (fun y => if m = y then K else 0) = 0 := by
        have := natSum_congr (n := m) (f := fun y => if m = y then K else 0) (g := fun _ => 0)
          (fun y hy => by rw [ite_neg (by omega)])
        rw [this, natSum_const, Nat.mul_zero]
      rw [hz, Nat.zero_add]
    · rw [ite_neg hvm, Nat.add_zero]
      exact ih (by omega)

/-- **Pure-Kernel Bijection Reindexing on `[0, p)`:**
    Any injective map `g : [0, p) → [0, p)` preserves `natSum p (fun s => f (g s)) = natSum p f`. -/
theorem natSum_reindex_of_inj {p : Nat} {g : Nat → Nat}
    (hbd : ∀ s, s < p → g s < p)
    (hinj : ∀ a b, a < p → b < p → g a = g b → a = b)
    (f : Nat → Nat) :
    natSum p (fun s => f (g s)) = natSum p f := by
  let cnt : Nat → Nat := fun y => natSum p (fun s => if g s = y then 1 else 0)
  have hcnt_le : ∀ y, y < p → cnt y ≤ 1 := fun y _ => natSum_indicator_le_one_of_inj hinj y
  have hcnt_sum : natSum p cnt = p := by
    dsimp only [cnt]
    rw [natSum_swap]
    have h1 : ∀ s, s < p → natSum p (fun y => if g s = y then 1 else 0) = 1 :=
      fun s hs => natSum_eq_single (hbd s hs) 1
    rw [natSum_congr h1, natSum_const, Nat.mul_one]
  have hcnt_eq : ∀ y, y < p → cnt y = 1 := eq_one_of_le_one_and_sum_eq hcnt_le hcnt_sum
  have hstep1 : natSum p (fun s => f (g s)) =
                natSum p (fun s => natSum p (fun y => if g s = y then f y else 0)) := by
    refine natSum_congr (fun s hs => ?_)
    have hsingle : natSum p (fun y => if g s = y then f y else 0) =
                   natSum p (fun y => if g s = y then f (g s) else 0) := by
      refine natSum_congr (fun y _ => ?_)
      by_cases heq : g s = y
      · rw [ite_pos heq, ite_pos heq, heq]
      · rw [ite_neg heq, ite_neg heq]
    rw [hsingle, natSum_eq_single (hbd s hs) (f (g s))]
  rw [hstep1, natSum_swap]
  refine natSum_congr (fun y hy => ?_)
  have hmul : natSum p (fun s => if g s = y then f y else 0) = cnt y * f y := by
    dsimp only [cnt]
    rw [Nat.mul_comm, ← natSum_mul_left]
    refine natSum_congr (fun s _ => ?_)
    by_cases heq : g s = y
    · rw [ite_pos heq, ite_pos heq, Nat.mul_one]
    · rw [ite_neg heq, ite_neg heq, Nat.mul_zero]
  rw [hmul, hcnt_eq y hy, Nat.one_mul]

/-- Affine shift `t ↦ (a + t) % p` is injective on `[0, p)`. -/
theorem add_mod_inj (p a : Nat) :
    ∀ t1 t2, t1 < p → t2 < p → (a + t1) % p = (a + t2) % p → t1 = t2 := by
  intro t1 t2 ht1 ht2 heq
  by_cases hle : t1 ≤ t2
  · by_cases hlt : t1 < t2
    · exfalso
      have h1 : ((a + t1) % p + (t2 - t1)) % p = (a + t1) % p := by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le hle, ← heq]
      have hdvd : p ∣ t2 - t1 := dvd_of_add_mod_eq (Nat.mod_lt _ (by omega)) h1
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · omega
  · exfalso
    have h1 : ((a + t2) % p + (t1 - t2)) % p = (a + t2) % p := by
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (by omega), heq]
    have hdvd : p ∣ t1 - t2 := dvd_of_add_mod_eq (Nat.mod_lt _ (by omega)) h1
    have := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Affine scaling `s ↦ (y0 + t * s) % p` is injective on `[0, p)` for prime `p` and `0 < t < p`. -/
theorem affine_mul_mod_inj {p : Nat} (hp : IsPrime p) (y0 t : Nat) (ht1 : 0 < t) (ht2 : t < p) :
    ∀ s1 s2, s1 < p → s2 < p → (y0 + t * s1) % p = (y0 + t * s2) % p → s1 = s2 := by
  intro s1 s2 hs1 hs2 heq
  by_cases hle : s1 ≤ s2
  · by_cases hlt : s1 < s2
    · exfalso
      have h1 : ((y0 + t * s1) % p + t * (s2 - s1)) % p = (y0 + t * s1) % p := by
        rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hle, ← heq]
      have hdvd : p ∣ t * (s2 - s1) := dvd_of_add_mod_eq (Nat.mod_lt _ (by omega)) h1
      exact isPrime_not_dvd_mul hp ht1 ht2 (by omega) (by omega) hdvd
    · omega
  · exfalso
    have h1 : ((y0 + t * s2) % p + t * (s1 - s2)) % p = (y0 + t * s2) % p := by
      rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega), heq]
    have hdvd : p ∣ t * (s1 - s2) := dvd_of_add_mod_eq (Nat.mod_lt _ (by omega)) h1
    exact isPrime_not_dvd_mul hp ht1 ht2 (by omega) (by omega) hdvd

/-- **Point-Pencil Partition Identity in `AG(2, p)`:**
    For EVERY prime `p`, EVERY `A ⊆ F_p^2`, and EVERY `(x0, y0) ∈ F_p^2` with `A x0 y0 = true`:
    `cardFp2 p A + p = lineCardFp2 p A x0 y0 0 1 + ∑_{s < p} lineCardFp2 p A x0 y0 1 s`. -/
theorem point_pencil_identity {p : Nat} (hp : IsPrime p) (A : Nat → Nat → Bool)
    (x0 y0 : Nat) (hx0 : x0 < p) (hy0 : y0 < p) (hA : A x0 y0 = true) :
    cardFp2 p A + p =
    lineCardFp2 p A x0 y0 0 1 + natSum p (fun s => lineCardFp2 p A x0 y0 1 s) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have h1 : cardFp2 p A = natSum p (fun t => natSum p (fun y => b2n (A ((x0 + t) % p) y))) := by
    unfold cardFp2
    exact (natSum_reindex_of_inj (fun t _ => Nat.mod_lt _ hp_pos) (add_mod_inj p x0)
      (fun x => natSum p (fun y => b2n (A x y)))).symm
  rw [h1]
  have hsplit_p : p = 1 + (p - 1) := by omega
  have h1_split :
      natSum p (fun t => natSum p (fun y => b2n (A ((x0 + t) % p) y))) =
      natSum p (fun y => b2n (A x0 y)) +
      natSum (p - 1) (fun u => natSum p (fun y => b2n (A ((x0 + (1 + u)) % p) y))) := by
    have hsp := natSum_split 1 (p - 1) (fun t => natSum p (fun y => b2n (A ((x0 + t) % p) y)))
    rw [← hsplit_p] at hsp
    rw [hsp]
    simp only [natSum_succ, natSum_zero, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt hx0]
  rw [h1_split]
  -- Vertical term at t = 0:
  have hvert : natSum p (fun y => b2n (A x0 y)) = lineCardFp2 p A x0 y0 0 1 := by
    unfold lineCardFp2
    have hre := (natSum_reindex_of_inj (fun t _ => Nat.mod_lt _ hp_pos) (add_mod_inj p y0)
      (fun y => b2n (A x0 y))).symm
    rw [hre]
    refine natSum_congr (fun t _ => ?_)
    rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hx0, Nat.mul_one]
  -- Non-vertical terms for t = u + 1 (u < p - 1):
  have hnonvert :
      natSum (p - 1) (fun u => natSum p (fun y => b2n (A ((x0 + (1 + u)) % p) y))) =
      natSum p (fun s => natSum (p - 1) (fun u => b2n (A ((x0 + (1 + u)) % p) ((y0 + (1 + u) * s) % p)))) := by
    have hinner : ∀ u, u < p - 1 →
        natSum p (fun y => b2n (A ((x0 + (1 + u)) % p) y)) =
        natSum p (fun s => b2n (A ((x0 + (1 + u)) % p) ((y0 + (1 + u) * s) % p))) := by
      intro u hu
      exact (natSum_reindex_of_inj (fun s _ => Nat.mod_lt _ hp_pos)
        (affine_mul_mod_inj hp y0 (1 + u) (by omega) (by omega))
        (fun y => b2n (A ((x0 + (1 + u)) % p) y))).symm
    rw [natSum_congr hinner, natSum_swap]
  -- Each slope line splits at t = 0 (contributing b2n (A x0 y0) = 1) plus t = 1..p-1:
  have hslopes :
      natSum p (fun s => lineCardFp2 p A x0 y0 1 s) =
      p + natSum p (fun s => natSum (p - 1) (fun u => b2n (A ((x0 + (1 + u)) % p) ((y0 + (1 + u) * s) % p)))) := by
    have hs : ∀ s, s < p →
        lineCardFp2 p A x0 y0 1 s =
        1 + natSum (p - 1) (fun u => b2n (A ((x0 + (1 + u)) % p) ((y0 + (1 + u) * s) % p))) := by
      intro s _
      unfold lineCardFp2
      have hsp := natSum_split 1 (p - 1) (fun t => b2n (A ((x0 + t * 1) % p) ((y0 + t * s) % p)))
      rw [← hsplit_p] at hsp
      rw [hsp]
      simp only [natSum_succ, natSum_zero, Nat.zero_add, Nat.zero_mul, Nat.add_zero,
                 Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0, hA, b2n, ite_true]
      congr 1
      refine natSum_congr (fun u _ => ?_)
      rw [Nat.mul_one]
    rw [natSum_congr hs, natSum_add, natSum_const, Nat.mul_one]
  rw [hvert, hnonvert, hslopes]
  omega

/-- **Universal All-Prime `AG(2, p)` Point-Pencil Ceiling:**
    For EVERY prime `p ≥ 5`, every `(p - 2)`-AP-free subset of `F_p^2` satisfies
    `|A| ≤ 1 + (p + 1) * (p - 4) = p^2 - 3p - 3`. -/
theorem all_prime_ag2_upper {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    (A : Nat → Nat → Bool) (hfree : IsKAPFreeFp2 (p - 2) p A) :
    cardFp2 p A ≤ 1 + (p + 1) * (p - 4) := by
  have harc : IsArcFp2 p (p - 3) A := (all_prime_p_minus_2_ap_iff_arc hp hp5 A).mp hfree
  by_cases h0 : cardFp2 p A = 0
  · rw [h0]; exact Nat.zero_le _
  · have hpos : 0 < cardFp2 p A := by omega
    -- Extract a point (x0, y0) with A x0 y0 = true
    have hexX : ∃ x0, x0 < p ∧ 0 < natSum p (fun y => b2n (A x0 y)) := by
      have hgen : ∀ m, 0 < natSum m (fun x => natSum p (fun y => b2n (A x y))) →
          ∃ x0, x0 < m ∧ 0 < natSum p (fun y => b2n (A x0 y)) := by
        intro m
        induction m with
        | zero => intro h; simp [natSum] at h
        | succ k ih =>
          intro h
          rw [natSum_succ] at h
          by_cases hk : 0 < natSum p (fun y => b2n (A k y))
          · exact ⟨k, Nat.lt_succ_self k, hk⟩
          · obtain ⟨x0, hx0, hpx⟩ := ih (by omega)
            exact ⟨x0, Nat.lt_succ_of_lt hx0, hpx⟩
      exact hgen p hpos
    obtain ⟨x0, hx0, hrow⟩ := hexX
    obtain ⟨y0, hy0, hA⟩ := exists_true_of_cardOn_pos (n := p) (S := A x0) hrow
    have hid := point_pencil_identity hp A x0 y0 hx0 hy0 hA
    have hv : lineCardFp2 p A x0 y0 0 1 ≤ p - 3 :=
      harc x0 y0 0 1 (Or.inr (by rw [Nat.mod_eq_of_lt (by omega)]; decide))
    have hs : natSum p (fun s => lineCardFp2 p A x0 y0 1 s) ≤ p * (p - 3) := by
      have := natSum_le (n := p) (f := fun s => lineCardFp2 p A x0 y0 1 s) (g := fun _ => p - 3)
        (fun s _ => harc x0 y0 1 s (Or.inl (by rw [Nat.mod_eq_of_lt (by omega)]; decide)))
      rw [natSum_const] at this
      exact this
    have hmul : (p + 1) * (p - 4) + p = p - 3 + p * (p - 3) - 1 := by
      have h1 : p - 3 = (p - 4) + 1 := by omega
      rw [h1, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    omega

/-! ### Part 3: Exact Pure-Kernel `r_3(F_5^2) = 6` -/

def witF5Points : List (Nat × Nat) := [(1, 0), (4, 0), (2, 2), (3, 2), (2, 3), (3, 3)]

def witF5 (x y : Nat) : Bool := witF5Points.contains (x % 5, y % 5)

theorem witF5_card : cardFp2 5 witF5 = 6 := by decide

theorem witF5_arc : IsArcFp2 5 2 witF5 := by
  intro x y dx dy hdir
  have hmod : lineCardFp2 5 witF5 x y dx dy = lineCardFp2 5 witF5 (x % 5) (y % 5) (dx % 5) (dy % 5) := by
    unfold lineCardFp2
    refine natSum_congr (fun t _ => ?_)
    unfold witF5
    have ex : (x + t * dx) % 5 = ((x % 5) + t * (dx % 5)) % 5 := by
      rw [Nat.add_mod x (t * dx), Nat.add_mod (x % 5) (t * (dx % 5)), Nat.mod_mod, Nat.mul_mod_mod]
    have ey : (y + t * dy) % 5 = ((y % 5) + t * (dy % 5)) % 5 := by
      rw [Nat.add_mod y (t * dy), Nat.add_mod (y % 5) (t * (dy % 5)), Nat.mod_mod, Nat.mul_mod_mod]
    rw [ex, ey]
  rw [hmod]
  have hcheck : ∀ x' y' dx' dy' : Fin 5,
      (dx'.val ≠ 0 ∨ dy'.val ≠ 0) → lineCardFp2 5 witF5 x'.val y'.val dx'.val dy'.val ≤ 2 := by decide
  exact hcheck ⟨x % 5, Nat.mod_lt _ (by decide)⟩ ⟨y % 5, Nat.mod_lt _ (by decide)⟩
    ⟨dx % 5, Nat.mod_lt _ (by decide)⟩ ⟨dy % 5, Nat.mod_lt _ (by decide)⟩ hdir

theorem witF5_3ap_free : IsKAPFreeFp2 3 5 witF5 :=
  (all_prime_p_minus_2_ap_iff_arc isPrime_5 (by decide) witF5).mpr witF5_arc

/-- **Exact Pure-Kernel `r_3(F_5^2) = 6`:**
    Upper bound via point-pencil saturation + horizontal parity (7 is odd). -/
theorem r3_F5_sq_upper (A : Nat → Nat → Bool) (hfree : IsKAPFreeFp2 3 5 A) :
    cardFp2 5 A ≤ 6 := by
  have hle7 : cardFp2 5 A ≤ 7 := by
    have := all_prime_ag2_upper isPrime_5 (by decide) A hfree
    omega
  by_cases h7 : cardFp2 5 A = 7
  · exfalso
    have harc : IsArcFp2 5 2 A := (all_prime_p_minus_2_ap_iff_arc isPrime_5 (by decide) A).mp hfree
    -- Every horizontal line y < 5 has size 0 or 2 (hence even!), contradicting cardFp2 5 A = 7!
    have hrow_even : ∀ y, y < 5 → (natSum 5 (fun x => b2n (A x y))) % 2 = 0 := by
      intro y hy
      by_cases hrow0 : natSum 5 (fun x => b2n (A x y)) = 0
      · rw [hrow0]
      · obtain ⟨x0, hx0, hA⟩ := exists_true_of_cardOn_pos (n := 5) (S := fun x => A x y)
          (by show 0 < natSum 5 (fun x => b2n (A x y)); omega)
        have hid := point_pencil_identity isPrime_5 A x0 y hx0 hy hA
        have hv : lineCardFp2 5 A x0 y 0 1 ≤ 2 := harc x0 y 0 1 (Or.inr (by decide))
        -- Separate slope s = 0 (horizontal line!) from s = 1..4
        have hsplit : natSum 5 (fun s => lineCardFp2 5 A x0 y 1 s) =
            lineCardFp2 5 A x0 y 1 0 + natSum 4 (fun u => lineCardFp2 5 A x0 y 1 (1 + u)) := by
          have := natSum_split 1 4 (fun s => lineCardFp2 5 A x0 y 1 s)
          simpa [natSum_succ, natSum_zero] using this
        have hrest : natSum 4 (fun u => lineCardFp2 5 A x0 y 1 (1 + u)) ≤ 8 := by
          have := natSum_le (n := 4) (f := fun u => lineCardFp2 5 A x0 y 1 (1 + u)) (g := fun _ => 2)
            (fun u _ => harc x0 y 1 (1 + u) (Or.inl (by decide)))
          rw [natSum_const] at this; exact this
        have hhoriz2 : lineCardFp2 5 A x0 y 1 0 = 2 := by
          have hle2 : lineCardFp2 5 A x0 y 1 0 ≤ 2 := harc x0 y 1 0 (Or.inl (by decide))
          omega
        have hrow_eq : natSum 5 (fun x => b2n (A x y)) = lineCardFp2 5 A x0 y 1 0 := by
          unfold lineCardFp2
          have hre := (natSum_reindex_of_inj (fun t _ => Nat.mod_lt _ (by decide)) (add_mod_inj 5 x0)
            (fun x => b2n (A x y))).symm
          rw [hre]
          refine natSum_congr (fun t _ => ?_)
          rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hy]
        rw [hrow_eq, hhoriz2]
    have hsum_even : (natSum 5 (fun y => natSum 5 (fun x => b2n (A x y)))) % 2 = 0 := by
      have hgen : ∀ m, m ≤ 5 → (natSum m (fun y => natSum 5 (fun x => b2n (A x y)))) % 2 = 0 := by
        intro m
        induction m with
        | zero => intro _; simp [natSum]
        | succ k ih =>
          intro hk
          rw [natSum_succ]
          have h1 := ih (by omega)
          have h2 := hrow_even k (by omega)
          omega
      exact hgen 5 (Nat.le_refl 5)
    have hswap : cardFp2 5 A = natSum 5 (fun y => natSum 5 (fun x => b2n (A x y))) := by
      unfold cardFp2; exact natSum_swap 5 5 _
    rw [hswap] at h7
    omega
  · omega

theorem r3_F5_sq_exact_6 :
    (IsKAPFreeFp2 3 5 witF5 ∧ cardFp2 5 witF5 = 6) ∧
    (∀ A : Nat → Nat → Bool, IsKAPFreeFp2 3 5 A → cardFp2 5 A ≤ 6) :=
  ⟨⟨witF5_3ap_free, witF5_card⟩, r3_F5_sq_upper⟩

/-! ### Part 4: World-First Complete Pure-Kernel Proof of `r_5(F_7^2) = 22` -/

/-- Canonical 56 affine lines of `AG(2, 7)`:
    `dir < 7` is slope `dir`, intercept `c < 7` (`y ≡ dir * x + c (mod 7)`);
    `dir = 7` is vertical line `x ≡ c (mod 7)`. -/
def onLine7 (dir c x y : Nat) : Bool :=
  if dir < 7 then decide (y % 7 = (dir * x + c) % 7)
  else decide (x % 7 = c % 7)

/-- Unique line intercept `c < 7` in parallel class `dir < 8` passing through `(x, y)`. -/
def lineOf7 (dir x y : Nat) : Nat :=
  if dir < 7 then (y % 7 + (7 - dir) * (x % 7)) % 7
  else x % 7

/-- Cardinality of `A ∩ L(dir, c)` in `AG(2, 7)`. -/
def lineSize7 (A : Nat → Nat → Bool) (dir c : Nat) : Nat :=
  natSum 7 (fun x => natSum 7 (fun y => if onLine7 dir c x y then b2n (A x y) else 0))

theorem lineOf7_lt (dir x y : Nat) : lineOf7 dir x y < 7 := by
  unfold lineOf7
  split <;> exact Nat.mod_lt _ (by decide)

theorem onLine7_iff_lineOf7 {dir c x y : Nat} (hdir : dir < 8) (hc : c < 7)
    (hx : x < 7) (hy : y < 7) :
    onLine7 dir c x y = decide (c = lineOf7 dir x y) := by
  have hdec : ∀ d : Fin 8, ∀ c' x' y' : Fin 7,
      onLine7 d.val c'.val x'.val y'.val = decide (c'.val = lineOf7 d.val x'.val y'.val) := by decide
  exact hdec ⟨dir, hdir⟩ ⟨c, hc⟩ ⟨x, hx⟩ ⟨y, hy⟩

/-- Multiplicative inverse mod 7 (`inv7 d * d ≡ 1 (mod 7)` for `1 ≤ d < 7`). -/
def inv7 (d : Nat) : Nat :=
  match d % 7 with
  | 1 => 1
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | 5 => 3
  | 6 => 6
  | _ => 0

/-- Unique intersection point of two non-parallel lines `(dir1, c1)` and `(dir2, c2)` in `AG(2, 7)`. -/
def interX7 (dir1 c1 dir2 c2 : Nat) : Nat :=
  if dir1 = 7 then c1 % 7
  else if dir2 = 7 then c2 % 7
  else (((c2 % 7) + 7 - (c1 % 7)) * inv7 ((dir1 + 7 - dir2) % 7)) % 7

def interY7 (dir1 c1 dir2 c2 : Nat) : Nat :=
  let x := interX7 dir1 c1 dir2 c2
  if dir1 < 7 then (dir1 * x + c1) % 7
  else (dir2 * x + c2) % 7

theorem interPt7_on_both {dir1 c1 dir2 c2 : Nat}
    (hd1 : dir1 < 8) (hc1 : c1 < 7) (hd2 : dir2 < 8) (hc2 : c2 < 7) (hne : dir1 ≠ dir2) :
    interX7 dir1 c1 dir2 c2 < 7 ∧
    interY7 dir1 c1 dir2 c2 < 7 ∧
    onLine7 dir1 c1 (interX7 dir1 c1 dir2 c2) (interY7 dir1 c1 dir2 c2) = true ∧
    onLine7 dir2 c2 (interX7 dir1 c1 dir2 c2) (interY7 dir1 c1 dir2 c2) = true := by
  have hcheck : ∀ d1 c1' d2 c2' : Nat, d1 < 8 → c1' < 7 → d2 < 8 → c2' < 7 → d1 ≠ d2 →
      interX7 d1 c1' d2 c2' < 7 ∧
      interY7 d1 c1' d2 c2' < 7 ∧
      onLine7 d1 c1' (interX7 d1 c1' d2 c2') (interY7 d1 c1' d2 c2') = true ∧
      onLine7 d2 c2' (interX7 d1 c1' d2 c2') (interY7 d1 c1' d2 c2') = true := by
    intro d1 c1' d2 c2' h1 hc1' h2 hc2' hne'
    have hltX : interX7 d1 c1' d2 c2' < 7 := by
      unfold interX7
      split
      · exact Nat.mod_lt _ (by decide)
      · split <;> exact Nat.mod_lt _ (by decide)
    have hltY : interY7 d1 c1' d2 c2' < 7 := by
      unfold interY7; split <;> exact Nat.mod_lt _ (by decide)
    refine ⟨hltX, hltY, ?_, ?_⟩
    · -- Verify onLine7 d1 c1' x y = true algebraically!
      unfold onLine7 interY7
      by_cases h1lt : d1 < 7
      · rw [ite_pos h1lt, ite_pos h1lt, decide_eq_true_eq, Nat.mod_mod]
      · have hd1_7 : d1 = 7 := by omega
        subst hd1_7
        rw [ite_neg (by decide : ¬(7 < 7)), decide_eq_true_eq]
        unfold interX7
        simp only [ite_true, Nat.mod_mod]
    · -- Verify onLine7 d2 c2' x y = true algebraically!
      unfold onLine7 interY7
      by_cases h2lt : d2 < 7
      · by_cases h1lt : d1 < 7
        · rw [ite_pos h2lt, ite_pos h1lt, decide_eq_true_eq, Nat.mod_mod]
          unfold interX7
          rw [ite_neg (by omega), ite_neg (by omega)]
          have hmul_inv : ∀ a : Fin 7, 0 < a.val → (a.val * inv7 a.val) % 7 = 1 := by decide
          let diff : Nat := (d1 + 7 - d2) % 7
          have hdiff_pos : 0 < diff := by
            dsimp only [diff]
            by_cases hgt : d2 < d1
            · have : d1 + 7 - d2 = (d1 - d2) + 7 := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            · have : d1 + 7 - d2 < 7 := by omega
              rw [Nat.mod_eq_of_lt this]; omega
          have hdiff_lt : diff < 7 := Nat.mod_lt _ (by decide)
          have hdi : (diff * inv7 diff) % 7 = 1 := hmul_inv ⟨diff, hdiff_lt⟩ hdiff_pos
          let dx : Nat := (c2' % 7 + 7 - c1' % 7)
          have hmod_step :
              (d1 * ((dx * inv7 diff) % 7) + c1') % 7 = (d2 * ((dx * inv7 diff) % 7) + c2') % 7 := by
            -- Suffices to show (d1 * dx * inv7 diff + c1') ≡ (d2 * dx * inv7 diff + c2') (mod 7)
            -- Rewrite d1 ≡ d2 + diff (mod 7)!
            have hd1_eq : (d2 + diff) % 7 = d1 := by
              dsimp only [diff]
              rw [Nat.add_mod_mod]
              have : d2 + (d1 + 7 - d2) = d1 + 7 := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt]
            have h1_rw : (d1 * ((dx * inv7 diff) % 7) + c1') % 7 =
                         ((d2 + diff) * (dx * inv7 diff) + c1') % 7 := by
              rw [← hd1_eq, Nat.add_mod, Nat.mul_mod ((d2 + diff) % 7), Nat.mod_mod, Nat.mod_mod,
                  ← Nat.mul_mod, ← Nat.add_mod]
            have h2_rw : (d2 * ((dx * inv7 diff) % 7) + c2') % 7 =
                         (d2 * (dx * inv7 diff) + c2') % 7 := by
              rw [Nat.add_mod, Nat.mul_mod d2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
            rw [h1_rw, h2_rw, Nat.add_mul, Nat.add_assoc]
            have hdiff_dx : (diff * (dx * inv7 diff) + c1') % 7 = c2' % 7 := by
              have hre : diff * (dx * inv7 diff) = dx * (diff * inv7 diff) := by ac_rfl
              rw [hre, Nat.add_mod, Nat.mul_mod dx, hdi, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]
              dsimp only [dx]
              rw [Nat.mod_eq_of_lt hc1', Nat.mod_eq_of_lt hc2']
              have : c2' + 7 - c1' + c1' = c2' + 7 := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc2']
            rw [Nat.add_mod (d2 * (dx * inv7 diff)), hdiff_dx, ← Nat.add_mod]
          exact hmod_step
        · have hd1_7 : d1 = 7 := by omega
          subst hd1_7
          rw [ite_pos h2lt, ite_neg (by decide : ¬(7 < 7)), decide_eq_true_eq, Nat.mod_mod]
      · have hd2_7 : d2 = 7 := by omega
        subst hd2_7
        rw [ite_neg (by decide : ¬(7 < 7)), decide_eq_true_eq]
        unfold interX7
        rw [ite_neg (by omega), ite_pos rfl, Nat.mod_mod]
  exact hcheck dir1 c1 dir2 c2 hd1 hc1 hd2 hc2 hne

/-- Every canonical line `lineSize7 A dir c` equals a parametric `lineCardFp2 7 A ...`. -/
theorem lineSize7_eq_lineCardFp2 (A : Nat → Nat → Bool) {dir c : Nat}
    (hdir : dir < 8) (hc : c < 7) :
    (dir < 7 → lineSize7 A dir c = lineCardFp2 7 A 0 c 1 dir) ∧
    (dir = 7 → lineSize7 A dir c = lineCardFp2 7 A c 0 0 1) := by
  constructor
  · intro hlt
    unfold lineSize7 lineCardFp2
    refine natSum_congr (fun x hx => ?_)
    have hinner : natSum 7 (fun y => if onLine7 dir c x y then b2n (A x y) else 0) =
                  b2n (A ((0 + x * 1) % 7) ((c + x * dir) % 7)) := by
      have ht : (0 + x * 1) % 7 = x := by rw [Nat.zero_add, Nat.mul_one, Nat.mod_eq_of_lt hx]
      have hy : (c + x * dir) % 7 = (dir * x + c) % 7 := by congr 1; rw [Nat.mul_comm, Nat.add_comm]
      rw [ht, hy]
      have heq : natSum 7 (fun y => if onLine7 dir c x y then b2n (A x y) else 0) =
                 natSum 7 (fun y => if (dir * x + c) % 7 = y then b2n (A x ((dir * x + c) % 7)) else 0) := by
        refine natSum_congr (fun y hy' => ?_)
        unfold onLine7
        rw [ite_pos hlt, Nat.mod_eq_of_lt hy']
        by_cases hye : (dir * x + c) % 7 = y
        · rw [ite_pos hye, hye]; simp
        · have hne : y ≠ (dir * x + c) % 7 := fun h => hye h.symm
          rw [ite_neg hye]; simp [hne]
      rw [heq, natSum_eq_single (Nat.mod_lt _ (by decide))]
    exact hinner
  · intro hd7
    subst hd7
    unfold lineSize7 lineCardFp2
    rw [natSum_swap]
    refine natSum_congr (fun y hy => ?_)
    have hx0 : (c + y * 0) % 7 = c := by rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hc]
    have hy0 : (0 + y * 1) % 7 = y := by rw [Nat.zero_add, Nat.mul_one, Nat.mod_eq_of_lt hy]
    rw [hx0, hy0]
    have heq : natSum 7 (fun x => if onLine7 7 c x y then b2n (A x y) else 0) =
               natSum 7 (fun x => if c = x then b2n (A c y) else 0) := by
      refine natSum_congr (fun x hx => ?_)
      have hon7 : onLine7 7 c x y = decide (x = c) := by
        unfold onLine7
        rw [ite_neg (by decide : ¬(7 < 7)), Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hc]
      rw [hon7]
      by_cases hce : c = x
      · rw [ite_pos hce, hce]; simp
      · have hne : x ≠ c := fun h => hce h.symm
        rw [ite_neg hce]; simp [hne]
    rw [heq, natSum_eq_single hc]

theorem lineSize7_le_4 {A : Nat → Nat → Bool} (harc : IsArcFp2 7 4 A)
    {dir c : Nat} (hdir : dir < 8) (hc : c < 7) :
    lineSize7 A dir c ≤ 4 := by
  have heq := lineSize7_eq_lineCardFp2 A hdir hc
  by_cases hlt : dir < 7
  · rw [heq.1 hlt]; exact harc 0 c 1 dir (Or.inl (by decide))
  · have hd7 : dir = 7 := by omega
    rw [heq.2 hd7]; exact harc c 0 0 1 (Or.inr (by decide))

/-- Parallel-class partition identity: every parallel class `dir < 8` partitions `F_7^2`. -/
theorem parallel_class_sum (A : Nat → Nat → Bool) {dir : Nat} (hdir : dir < 8) :
    natSum 7 (fun c => lineSize7 A dir c) = cardFp2 7 A := by
  unfold lineSize7 cardFp2
  rw [natSum_swap]
  refine natSum_congr (fun x hx => ?_)
  rw [natSum_swap]
  refine natSum_congr (fun y hy => ?_)
  have h1 : natSum 7 (fun c => if onLine7 dir c x y then b2n (A x y) else 0) =
            natSum 7 (fun c => if lineOf7 dir x y = c then b2n (A x y) else 0) := by
    refine natSum_congr (fun c hc => ?_)
    rw [onLine7_iff_lineOf7 hdir hc hx hy]
    by_cases hce : lineOf7 dir x y = c
    · rw [ite_pos hce, hce]; simp
    · have hne : c ≠ lineOf7 dir x y := fun h => hce h.symm
      rw [ite_neg hce]; simp [hne]
  rw [h1, natSum_eq_single (lineOf7_lt dir x y)]

/-- Number of lines in the 8-line pencil through `(x0, y0)` that contain `(x, y)` is 8 if equal, 1 otherwise. -/
theorem pencil_incidence_count7 (x0 y0 x y : Nat) (hx0 : x0 < 7) (hy0 : y0 < 7)
    (hx : x < 7) (hy : y < 7) :
    natSum 8 (fun dir => if onLine7 dir (lineOf7 dir x0 y0) x y then 1 else 0) =
    if x = x0 ∧ y = y0 then 8 else 1 := by
  -- Reduce to (dx, dy) = ((x + 7 - x0) % 7, (y + 7 - y0) % 7) via algebraic equivalence!
  have hshift : ∀ dir, dir < 8 →
      onLine7 dir (lineOf7 dir x0 y0) x y =
      onLine7 dir 0 ((x + 7 - x0) % 7) ((y + 7 - y0) % 7) := by
    intro dir hdir
    unfold onLine7 lineOf7
    by_cases hlt : dir < 7
    · rw [ite_pos hlt, ite_pos hlt, ite_pos hlt]
      simp only [Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0, Nat.mod_eq_of_lt hy,
                 Nat.mod_mod, Nat.add_zero]
      have hiff : y = (dir * x + (y0 + (7 - dir) * x0) % 7) % 7 ↔
                  (y + 7 - y0) % 7 = (dir * ((x + 7 - x0) % 7)) % 7 := by
        have hcheck : ∀ d a b u v : Nat, d < 7 → a < 7 → b < 7 → u < 7 → v < 7 →
            (v = (d * u + (b + (7 - d) * a) % 7) % 7 ↔
             (v + 7 - b) % 7 = (d * ((u + 7 - a) % 7)) % 7) := by
          intro d a b u v hd ha hb hu hv
          rw [Nat.add_mod_mod, Nat.mul_mod_mod]
          have h1 : (d * u + (b + (7 - d) * a)) % 7 = (b + d * (u + 7 - a)) % 7 := by
            have hA : (d * u + (b + (7 - d) * a) + d * a) % 7 = (d * u + b) % 7 := by
              have h7a : (7 - d) * a + d * a = 7 * a := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              have heqA : d * u + (b + (7 - d) * a) + d * a = (d * u + b) + a * 7 := by
                have : (7 - d) * a + d * a = a * 7 := by rw [h7a, Nat.mul_comm]
                omega
              rw [heqA, Nat.add_mul_mod_self_right]
            have hB : (b + d * (u + 7 - a) + d * a) % 7 = (d * u + b) % 7 := by
              have h7d : d * (u + 7 - a) + d * a = d * u + d * 7 := by
                rw [← Nat.mul_add]
                have : u + 7 - a + a = u + 7 := by omega
                rw [this, Nat.mul_add]
              have heqB : b + d * (u + 7 - a) + d * a = (d * u + b) + d * 7 := by omega
              rw [heqB, Nat.add_mul_mod_self_right]
            have hcancel : ∀ P Q K : Nat, (P + K) % 7 = (Q + K) % 7 → P % 7 = Q % 7 := by
              intro P Q K heq
              have hfin : ∀ p' q' k' : Fin 7,
                  (p'.val + k'.val) % 7 = (q'.val + k'.val) % 7 → p'.val = q'.val := by decide
              rw [Nat.add_mod P, Nat.add_mod Q] at heq
              exact hfin ⟨P % 7, Nat.mod_lt _ (by decide)⟩ ⟨Q % 7, Nat.mod_lt _ (by decide)⟩
                ⟨K % 7, Nat.mod_lt _ (by decide)⟩ heq
            exact hcancel _ _ (d * a) (hA.trans hB.symm)
          rw [h1]
          have hfin2 : ∀ v' b' r : Fin 7,
              (v'.val = (b'.val + r.val) % 7 ↔ (v'.val + 7 - b'.val) % 7 = r.val) := by decide
          have hr : (d * (u + 7 - a)) % 7 < 7 := Nat.mod_lt _ (by decide)
          rw [← Nat.add_mod_mod b (d * (u + 7 - a)) 7]
          exact hfin2 ⟨v, hv⟩ ⟨b, hb⟩ ⟨(d * (u + 7 - a)) % 7, hr⟩
        exact hcheck dir x0 y0 x y hlt hx0 hy0 hx hy
      exact Bool.eq_iff_iff.mpr (by simpa [Nat.add_mod_mod, Nat.mul_mod_mod] using hiff)
    · rw [ite_neg hlt, ite_neg hlt, ite_neg hlt]
      simp only [Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hx, Nat.mod_mod]
      have hfin : ∀ u a : Fin 7, (u.val = a.val ↔ (u.val + 7 - a.val) % 7 = 0) := by decide
      exact Bool.eq_iff_iff.mpr (by simpa using hfin ⟨x, hx⟩ ⟨x0, hx0⟩)
  have hcongr_sum :
      natSum 8 (fun dir => if onLine7 dir (lineOf7 dir x0 y0) x y then 1 else 0) =
      natSum 8 (fun dir => if onLine7 dir 0 ((x + 7 - x0) % 7) ((y + 7 - y0) % 7) then 1 else 0) :=
    natSum_congr (fun dir hdir => by rw [hshift dir hdir])
  rw [hcongr_sum]
  have hzero : ∀ dx dy : Fin 7,
      natSum 8 (fun dir => if onLine7 dir 0 dx.val dy.val then 1 else 0) =
      if dx.val = 0 ∧ dy.val = 0 then 8 else 1 := by decide
  rw [hzero ⟨(x + 7 - x0) % 7, Nat.mod_lt _ (by decide)⟩ ⟨(y + 7 - y0) % 7, Nat.mod_lt _ (by decide)⟩]
  have heq_iff : ((x + 7 - x0) % 7 = 0 ∧ (y + 7 - y0) % 7 = 0) ↔ (x = x0 ∧ y = y0) := by
    have hfin : ∀ u a : Fin 7, ((u.val + 7 - a.val) % 7 = 0 ↔ u.val = a.val) := by decide
    rw [hfin ⟨x, hx⟩ ⟨x0, hx0⟩, hfin ⟨y, hy⟩ ⟨y0, hy0⟩]
  by_cases h : x = x0 ∧ y = y0
  · rw [ite_pos h, ite_pos (heq_iff.mpr h)]
  · rw [ite_neg h, ite_neg (fun h' => h (heq_iff.mp h'))]

/-- **Universal 8-Line Point-Pencil Sum in `AG(2, 7)` (Works for BOTH interior & exterior points!):**
    For EVERY `(x0, y0) ∈ F_7^2`, `∑_{dir < 8} lineSize7 A dir (lineOf7 dir x0 y0) = cardFp2 7 A + 7 * b2n (A x0 y0)`. -/
theorem pencil_sum_all_pts7 (A : Nat → Nat → Bool) {x0 y0 : Nat} (hx0 : x0 < 7) (hy0 : y0 < 7) :
    natSum 8 (fun dir => lineSize7 A dir (lineOf7 dir x0 y0)) =
    cardFp2 7 A + 7 * b2n (A x0 y0) := by
  unfold lineSize7 cardFp2
  rw [natSum_swap]
  have hinner : ∀ x, x < 7 →
      natSum 8 (fun dir => natSum 7 (fun y => if onLine7 dir (lineOf7 dir x0 y0) x y then b2n (A x y) else 0)) =
      natSum 7 (fun y => (if x = x0 ∧ y = y0 then 8 else 1) * b2n (A x y)) := by
    intro x hx
    rw [natSum_swap]
    refine natSum_congr (fun y hy => ?_)
    have hmul : natSum 8 (fun dir => if onLine7 dir (lineOf7 dir x0 y0) x y then b2n (A x y) else 0) =
                natSum 8 (fun dir => if onLine7 dir (lineOf7 dir x0 y0) x y then 1 else 0) * b2n (A x y) := by
      rw [Nat.mul_comm, ← natSum_mul_left]
      refine natSum_congr (fun dir _ => ?_)
      by_cases h : onLine7 dir (lineOf7 dir x0 y0) x y = true
      · rw [ite_pos h, ite_pos h, Nat.mul_one]
      · rw [ite_neg h, ite_neg h, Nat.mul_zero]
    rw [hmul, pencil_incidence_count7 x0 y0 x y hx0 hy0 hx hy]
  rw [natSum_congr hinner]
  have hsplit : ∀ x, x < 7 →
      natSum 7 (fun y => (if x = x0 ∧ y = y0 then 8 else 1) * b2n (A x y)) =
      natSum 7 (fun y => b2n (A x y)) + natSum 7 (fun y => if x = x0 ∧ y = y0 then 7 * b2n (A x0 y0) else 0) := by
    intro x _
    rw [← natSum_add]
    refine natSum_congr (fun y _ => ?_)
    by_cases h : x = x0 ∧ y = y0
    · rw [ite_pos h, ite_pos h, h.1, h.2]; omega
    · rw [ite_neg h, ite_neg h, Nat.one_mul, Nat.add_zero]
  rw [natSum_congr hsplit, natSum_add]
  congr 1
  have hsingle : natSum 7 (fun x => natSum 7 (fun y => if x = x0 ∧ y = y0 then 7 * b2n (A x0 y0) else 0)) =
                 natSum 7 (fun x => if x0 = x then 7 * b2n (A x0 y0) else 0) := by
    refine natSum_congr (fun x _ => ?_)
    by_cases hx : x0 = x
    · rw [ite_pos hx, ← hx]
      have hy1 : natSum 7 (fun y => if x0 = x0 ∧ y = y0 then 7 * b2n (A x0 y0) else 0) =
                 natSum 7 (fun y => if y0 = y then 7 * b2n (A x0 y0) else 0) := by
        refine natSum_congr (fun y _ => ?_)
        by_cases hye : y0 = y
        · rw [ite_pos hye, ite_pos ⟨rfl, hye.symm⟩]
        · rw [ite_neg hye, ite_neg (fun h => hye h.2.symm)]
      rw [hy1, natSum_eq_single hy0]
    · rw [ite_neg hx]
      have hz := natSum_congr (n := 7) (f := fun y => if x = x0 ∧ y = y0 then 7 * b2n (A x0 y0) else 0)
        (g := fun _ => 0) (fun y _ => by rw [ite_neg (fun h => hx h.1.symm)])
      rw [hz, natSum_const, Nat.mul_zero]
  rw [hsingle, natSum_eq_single hx0]

/-- Shrink any `(k, 4)`-arc of size `≥ 23` in `AG(2, 7)` down to an exact `(23, 4)`-arc. -/
theorem shrink_arc7_to_23 (A : Nat → Nat → Bool) (harc : IsArcFp2 7 4 A) (hge : 23 ≤ cardFp2 7 A) :
    ∃ K : Nat → Nat → Bool, IsArcFp2 7 4 K ∧ cardFp2 7 K = 23 := by
  have hgen : ∀ d, ∀ B : Nat → Nat → Bool, IsArcFp2 7 4 B → cardFp2 7 B = 23 + d →
      ∃ K : Nat → Nat → Bool, IsArcFp2 7 4 K ∧ cardFp2 7 K = 23 := by
    intro d
    induction d with
    | zero => intro B hB hcard; exact ⟨B, hB, hcard⟩
    | succ m ih =>
      intro B hB hcard
      -- Pick any (x0, y0) with B x0 y0 = true and delete it
      have hexX : ∃ x0, x0 < 7 ∧ 0 < natSum 7 (fun y => b2n (B x0 y)) := by
        have hscan : ∀ k, 0 < natSum k (fun x => natSum 7 (fun y => b2n (B x y))) →
            ∃ x0, x0 < k ∧ 0 < natSum 7 (fun y => b2n (B x0 y)) := by
          intro k
          induction k with
          | zero => intro h; simp [natSum] at h
          | succ r ihr =>
            intro h; rw [natSum_succ] at h
            by_cases hr : 0 < natSum 7 (fun y => b2n (B r y))
            · exact ⟨r, Nat.lt_succ_self r, hr⟩
            · obtain ⟨x0, hx0, hp⟩ := ihr (by omega)
              exact ⟨x0, Nat.lt_succ_of_lt hx0, hp⟩
        exact hscan 7 (by unfold cardFp2 at hcard; omega)
      obtain ⟨x0, hx0, hrow⟩ := hexX
      obtain ⟨y0, hy0, hBxy⟩ := exists_true_of_cardOn_pos (n := 7) (S := B x0) hrow
      let B' : Nat → Nat → Bool := fun x y => if x = x0 ∧ y = y0 then false else B x y
      have hle_pt : ∀ x y, b2n (B' x y) ≤ b2n (B x y) := by
        intro x y; dsimp only [B']; split
        · simp [b2n]
        · exact Nat.le_refl _
      have hB'_arc : IsArcFp2 7 4 B' := by
        intro x y dx dy hdir
        have h1 : lineCardFp2 7 B' x y dx dy ≤ lineCardFp2 7 B x y dx dy :=
          natSum_le (fun t _ => hle_pt _ _)
        exact Nat.le_trans h1 (hB x y dx dy hdir)
      have hB'_card : cardFp2 7 B' + 1 = cardFp2 7 B := by
        unfold cardFp2
        have hdiff : ∀ x, x < 7 →
            natSum 7 (fun y => b2n (B' x y)) + (if x0 = x then 1 else 0) =
            natSum 7 (fun y => b2n (B x y)) := by
          intro x _
          by_cases hx : x0 = x
          · rw [ite_pos hx, ← hx]
            have hs : natSum 7 (fun y => b2n (B' x0 y) + if y0 = y then 1 else 0) =
                      natSum 7 (fun y => b2n (B x0 y)) := by
              refine natSum_congr (fun y _ => ?_)
              dsimp only [B']
              by_cases hy : y0 = y
              · rw [ite_pos ⟨rfl, hy.symm⟩, ite_pos hy, ← hy, hBxy]; decide
              · rw [ite_neg (fun h => hy h.2.symm), ite_neg hy, Nat.add_zero]
            rw [natSum_add, natSum_eq_single hy0] at hs
            exact hs
          · rw [ite_neg hx, Nat.add_zero]
            refine natSum_congr (fun y _ => ?_)
            dsimp only [B']
            rw [ite_neg (fun h => hx h.1.symm)]
        have hsum := natSum_congr hdiff
        rw [natSum_add, natSum_eq_single hx0] at hsum
        exact hsum
      exact ih B' hB'_arc (by omega)
  exact hgen (cardFp2 7 A - 23) A harc (by omega)

/-- **Core Theorem (`no_23_4_arc_AG2_7`):**
    There is NO `(23, 4)`-arc in `AG(2, 7)` (complete pure-kernel elementary double-counting proof). -/
theorem no_23_4_arc_AG2_7 (K : Nat → Nat → Bool) (harc : IsArcFp2 7 4 K) (h23 : cardFp2 7 K = 23) :
    False := by
  have hline_le : ∀ dir c, dir < 8 → c < 7 → lineSize7 K dir c ≤ 4 :=
    fun dir c hd hc => lineSize7_le_4 harc hd hc
  -- Step 1: No 1-lines exist!
  have hno1 : ∀ dir c, dir < 8 → c < 7 → lineSize7 K dir c ≠ 1 := by
    intro dir c hd hc h1
    -- Since lineSize7 = 1 > 0, there exists (x0, y0) on line (dir, c) with K x0 y0 = true
    have hexX : ∃ x0, x0 < 7 ∧ 0 < natSum 7 (fun y => if onLine7 dir c x0 y then b2n (K x0 y) else 0) := by
      have hscan : ∀ m, 0 < natSum m (fun x => natSum 7 (fun y => if onLine7 dir c x y then b2n (K x y) else 0)) →
          ∃ x0, x0 < m ∧ 0 < natSum 7 (fun y => if onLine7 dir c x0 y then b2n (K x0 y) else 0) := by
        intro m
        induction m with
        | zero => intro h; simp [natSum] at h
        | succ k ih =>
          intro h; rw [natSum_succ] at h
          by_cases hk : 0 < natSum 7 (fun y => if onLine7 dir c k y then b2n (K k y) else 0)
          · exact ⟨k, Nat.lt_succ_self k, hk⟩
          · obtain ⟨x0, hx0, hp⟩ := ih (by omega)
            exact ⟨x0, Nat.lt_succ_of_lt hx0, hp⟩
      exact hscan 7 (by unfold lineSize7 at h1; omega)
    obtain ⟨x0, hx0, hrow⟩ := hexX
    have hexY : ∃ y0, y0 < 7 ∧ onLine7 dir c x0 y0 = true ∧ K x0 y0 = true := by
      have hscan : ∀ m, 0 < natSum m (fun y => if onLine7 dir c x0 y then b2n (K x0 y) else 0) →
          ∃ y0, y0 < m ∧ onLine7 dir c x0 y0 = true ∧ K x0 y0 = true := by
        intro m
        induction m with
        | zero => intro h; simp [natSum] at h
        | succ k ih =>
          intro h; rw [natSum_succ] at h
          by_cases hk : onLine7 dir c x0 k = true ∧ K x0 k = true
          · exact ⟨k, Nat.lt_succ_self k, hk.1, hk.2⟩
          · have hz : (if onLine7 dir c x0 k then b2n (K x0 k) else 0) = 0 := by
              cases h1' : onLine7 dir c x0 k <;> cases h2' : K x0 k
              · rfl
              · rfl
              · rfl
              · exfalso; exact hk ⟨h1', h2'⟩
            rw [hz, Nat.add_zero] at h
            obtain ⟨y0, hy0, ho, hK⟩ := ih h
            exact ⟨y0, Nat.lt_succ_of_lt hy0, ho, hK⟩
      exact hscan 7 hrow
    obtain ⟨y0, hy0, hon, hKxy⟩ := hexY
    have hc_eq : c = lineOf7 dir x0 y0 := by
      have := onLine7_iff_lineOf7 hd hc hx0 hy0
      rw [hon] at this
      exact of_decide_eq_true this.symm
    have hpen := pencil_sum_all_pts7 K hx0 hy0
    rw [h23, hKxy] at hpen
    -- Sum of the 8 lines through (x0, y0) is 30, while one line (dir) has size 1 and the other 7 have size ≤ 4 → ≤ 29!
    have hbound : natSum 8 (fun d => lineSize7 K d (lineOf7 d x0 y0)) ≤
                  natSum 8 (fun d => if dir = d then 1 else 4) := by
      refine natSum_le (fun d hd' => ?_)
      by_cases hed : dir = d
      · rw [ite_pos hed, ← hed, ← hc_eq, h1]; exact Nat.le_refl 1
      · rw [ite_neg hed]; exact hline_le d (lineOf7 d x0 y0) hd' (lineOf7_lt d x0 y0)
    have h29 : natSum 8 (fun d => if dir = d then 1 else 4) + 3 = 32 := by
      have hadd : natSum 8 (fun d => (if dir = d then 1 else 4) + (if dir = d then 3 else 0)) = 32 := by
        have := natSum_congr (n := 8)
          (f := fun d => (if dir = d then 1 else 4) + (if dir = d then 3 else 0))
          (g := fun _ => 4) (fun d _ => by by_cases h : dir = d <;> simp [h])
        rw [this, natSum_const]
      rw [natSum_add, natSum_eq_single hd 3] at hadd
      exact hadd
    have hb1 : b2n true = 1 := rfl
    rw [hb1] at hpen
    omega
  -- Step 2: Deficit double-counting identity: ∑_{all 56 lines} m * (4 - m) = 46!
  have hdef_sum :
      natSum 8 (fun dir => natSum 7 (fun c => lineSize7 K dir c * (4 - lineSize7 K dir c))) = 46 := by
    have hpt : ∀ x, x < 7 → ∀ y, y < 7 →
        natSum 8 (fun dir => b2n (K x y) * (4 - lineSize7 K dir (lineOf7 dir x y))) = 2 * b2n (K x y) := by
      intro x hx y hy
      cases hKxy : K x y
      · have hb0 : b2n false = 0 := rfl
        simp only [hb0, Nat.zero_mul]
        have := natSum_const 8 0; simpa using this
      · have hb1 : b2n true = 1 := rfl
        simp only [hb1, Nat.one_mul]
        have hpen := pencil_sum_all_pts7 K hx hy
        rw [h23, hKxy, hb1] at hpen
        have hadd : natSum 8 (fun dir => (4 - lineSize7 K dir (lineOf7 dir x y)) + lineSize7 K dir (lineOf7 dir x y)) = 32 := by
          have := natSum_congr (n := 8)
            (f := fun dir => (4 - lineSize7 K dir (lineOf7 dir x y)) + lineSize7 K dir (lineOf7 dir x y))
            (g := fun _ => 4)
            (fun dir hd => Nat.sub_add_cancel (hline_le dir (lineOf7 dir x y) hd (lineOf7_lt dir x y)))
          rw [this, natSum_const]
        rw [natSum_add] at hadd
        omega
    have htot_pt :
        natSum 7 (fun x => natSum 7 (fun y =>
          natSum 8 (fun dir => b2n (K x y) * (4 - lineSize7 K dir (lineOf7 dir x y))))) = 46 := by
      have h1 : ∀ x, x < 7 →
          natSum 7 (fun y => natSum 8 (fun dir => b2n (K x y) * (4 - lineSize7 K dir (lineOf7 dir x y)))) =
          2 * natSum 7 (fun y => b2n (K x y)) := by
        intro x hx
        rw [← natSum_mul_left]
        exact natSum_congr (fun y hy => hpt x hx y hy)
      rw [natSum_congr h1, natSum_mul_left]
      exact by unfold cardFp2 at h23; omega
    -- Swap sums to express LHS as ∑_{dir} ∑_{c} lineSize7 * (4 - lineSize7)!
    have hlhs :
        natSum 8 (fun dir => natSum 7 (fun c => lineSize7 K dir c * (4 - lineSize7 K dir c))) =
        natSum 7 (fun x => natSum 7 (fun y =>
          natSum 8 (fun dir => b2n (K x y) * (4 - lineSize7 K dir (lineOf7 dir x y))))) := by
      have hstep : ∀ dir, dir < 8 →
          natSum 7 (fun c => lineSize7 K dir c * (4 - lineSize7 K dir c)) =
          natSum 7 (fun x => natSum 7 (fun y => b2n (K x y) * (4 - lineSize7 K dir (lineOf7 dir x y)))) := by
        intro dir hd
        have h1 : ∀ c, c < 7 →
            lineSize7 K dir c * (4 - lineSize7 K dir c) =
            natSum 7 (fun x => natSum 7 (fun y =>
              if onLine7 dir c x y then b2n (K x y) * (4 - lineSize7 K dir c) else 0)) := by
          intro c _
          unfold lineSize7
          rw [Nat.mul_comm, ← natSum_mul_left]
          refine natSum_congr (fun x _ => ?_)
          rw [← natSum_mul_left]
          refine natSum_congr (fun y _ => ?_)
          by_cases h : onLine7 dir c x y = true
          · rw [ite_pos h, ite_pos h, Nat.mul_comm]
          · rw [ite_neg h, ite_neg h, Nat.mul_zero]
        rw [natSum_congr h1, natSum_swap]
        refine natSum_congr (fun x hx => ?_)
        rw [natSum_swap]
        refine natSum_congr (fun y hy => ?_)
        have h2 : natSum 7 (fun c => if onLine7 dir c x y then b2n (K x y) * (4 - lineSize7 K dir c) else 0) =
                  natSum 7 (fun c => if lineOf7 dir x y = c then b2n (K x y) * (4 - lineSize7 K dir (lineOf7 dir x y)) else 0) := by
          refine natSum_congr (fun c hc => ?_)
          rw [onLine7_iff_lineOf7 hd hc hx hy]
          by_cases hce : lineOf7 dir x y = c
          · rw [ite_pos hce, ← hce]; simp
          · have hne : c ≠ lineOf7 dir x y := fun h => hce h.symm
            rw [ite_neg hce]; simp [hne]
        rw [h2, natSum_eq_single (lineOf7_lt dir x y)]
      rw [natSum_congr hstep, natSum_swap]
      refine natSum_congr (fun x _ => ?_)
      rw [natSum_swap]
    rw [hlhs, htot_pt]
  -- Step 3: Per-class line counts n_m(dir) and totals t_m!
  let nClass : Nat → Nat → Nat := fun m dir =>
    natSum 7 (fun c => if lineSize7 K dir c = m then 1 else 0)
  let tCount : Nat → Nat := fun m => natSum 8 (fun dir => nClass m dir)
  -- Per parallel class identities:
  have hclass_ident : ∀ dir, dir < 8 →
      nClass 0 dir + nClass 2 dir + nClass 3 dir + nClass 4 dir = 7 ∧
      2 * nClass 2 dir + 3 * nClass 3 dir + 4 * nClass 4 dir = 23 ∧
      4 * nClass 2 dir + 3 * nClass 3 dir =
        natSum 7 (fun c => lineSize7 K dir c * (4 - lineSize7 K dir c)) := by
    intro dir hd
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [nClass]
      rw [← natSum_add, ← natSum_add, ← natSum_add]
      have h1 : ∀ c, c < 7 →
          (if lineSize7 K dir c = 0 then 1 else 0) +
          (if lineSize7 K dir c = 2 then 1 else 0) +
          (if lineSize7 K dir c = 3 then 1 else 0) +
          (if lineSize7 K dir c = 4 then 1 else 0) = 1 := by
        intro c hc
        have hle := hline_le dir c hd hc
        have hne1 := hno1 dir c hd hc
        have hcases : lineSize7 K dir c = 0 ∨ lineSize7 K dir c = 2 ∨
                      lineSize7 K dir c = 3 ∨ lineSize7 K dir c = 4 := by omega
        rcases hcases with h | h | h | h <;> simp [h]
      rw [natSum_congr h1, natSum_const, Nat.mul_one]
    · dsimp only [nClass]
      rw [← natSum_mul_left, ← natSum_mul_left, ← natSum_mul_left, ← natSum_add, ← natSum_add]
      have h1 : ∀ c, c < 7 →
          2 * (if lineSize7 K dir c = 2 then 1 else 0) +
          3 * (if lineSize7 K dir c = 3 then 1 else 0) +
          4 * (if lineSize7 K dir c = 4 then 1 else 0) = lineSize7 K dir c := by
        intro c hc
        have hle := hline_le dir c hd hc
        have hne1 := hno1 dir c hd hc
        have hcases : lineSize7 K dir c = 0 ∨ lineSize7 K dir c = 2 ∨
                      lineSize7 K dir c = 3 ∨ lineSize7 K dir c = 4 := by omega
        rcases hcases with h | h | h | h <;> simp [h]
      rw [natSum_congr h1, parallel_class_sum K hd, h23]
    · dsimp only [nClass]
      rw [← natSum_mul_left, ← natSum_mul_left, ← natSum_add]
      refine natSum_congr (fun c hc => ?_)
      have hle := hline_le dir c hd hc
      have hne1 := hno1 dir c hd hc
      have hcases : lineSize7 K dir c = 0 ∨ lineSize7 K dir c = 2 ∨
                    lineSize7 K dir c = 3 ∨ lineSize7 K dir c = 4 := by omega
      rcases hcases with h | h | h | h <;> simp [h]
  -- Summing the per-class identities over all 8 parallel classes:
  have ht_sum56 : tCount 0 + tCount 2 + tCount 3 + tCount 4 = 56 := by
    dsimp only [tCount]
    rw [← natSum_add, ← natSum_add, ← natSum_add]
    rw [natSum_congr (fun d hd => (hclass_ident d hd).1), natSum_const]
  have ht_sum184 : 2 * tCount 2 + 3 * tCount 3 + 4 * tCount 4 = 184 := by
    dsimp only [tCount]
    rw [← natSum_mul_left, ← natSum_mul_left, ← natSum_mul_left, ← natSum_add, ← natSum_add]
    rw [natSum_congr (fun d hd => (hclass_ident d hd).2.1), natSum_const]
  have ht_sum46 : 4 * tCount 2 + 3 * tCount 3 = 46 := by
    dsimp only [tCount]
    rw [← natSum_mul_left, ← natSum_mul_left, ← natSum_add]
    rw [natSum_congr (fun d hd => (hclass_ident d hd).2.2), hdef_sum]
  -- Parallel-class law: n2(dir) + 2 * n0(dir) ≤ 2 for every dir < 8!
  have hclass_bound : ∀ dir, dir < 8 → nClass 2 dir + 2 * nClass 0 dir ≤ 2 := by
    intro dir hd
    obtain ⟨h1, h2, _⟩ := hclass_ident dir hd
    omega
  have ht_bound : tCount 2 + 2 * tCount 0 ≤ 16 := by
    dsimp only [tCount]
    rw [← natSum_mul_left, ← natSum_add]
    have := natSum_le hclass_bound
    rw [natSum_const] at this
    exact this
  -- Pure `omega` kills (5, 7) and forces t0 = 6, t2 = 1!
  have ht0_6 : tCount 0 = 6 := by omega
  have ht2_1 : tCount 2 = 1 := by omega
  -- Step 4: Extract the unique 2-line (dir2, c2) and kill (t0 = 6, t2 = 1) via exterior points!
  have hex_dir2 : ∃ dir2, dir2 < 8 ∧ 0 < nClass 2 dir2 := by
    have hscan : ∀ m, 0 < natSum m (fun d => nClass 2 d) → ∃ d, d < m ∧ 0 < nClass 2 d := by
      intro m
      induction m with
      | zero => intro h; simp [natSum] at h
      | succ k ih =>
        intro h; rw [natSum_succ] at h
        by_cases hk : 0 < nClass 2 k
        · exact ⟨k, Nat.lt_succ_self k, hk⟩
        · obtain ⟨d, hd, hp⟩ := ih (by omega)
          exact ⟨d, Nat.lt_succ_of_lt hd, hp⟩
    exact hscan 8 (by dsimp only [tCount] at ht2_1; omega)
  obtain ⟨dir2, hdir2, hn2_pos⟩ := hex_dir2
  have hex_c2 : ∃ c2, c2 < 7 ∧ lineSize7 K dir2 c2 = 2 := by
    have hscan : ∀ m, 0 < natSum m (fun c => if lineSize7 K dir2 c = 2 then 1 else 0) →
        ∃ c, c < m ∧ lineSize7 K dir2 c = 2 := by
      intro m
      induction m with
      | zero => intro h; simp [natSum] at h
      | succ k ih =>
        intro h; rw [natSum_succ] at h
        by_cases hk : lineSize7 K dir2 k = 2
        · exact ⟨k, Nat.lt_succ_self k, hk⟩
        · rw [ite_neg hk, Nat.add_zero] at h
          obtain ⟨c, hc, heq⟩ := ih h
          exact ⟨c, Nat.lt_succ_of_lt hc, heq⟩
    exact hscan 7 hn2_pos
  obtain ⟨c2, hc2, hL2_size⟩ := hex_c2
  -- Class dir2 has NO 0-line (since n2(dir2) ≥ 1 and n2(dir2) + 2*n0(dir2) ≤ 2)!
  have hn0_dir2 : nClass 0 dir2 = 0 := by
    have := hclass_bound dir2 hdir2; omega
  have hno0_dir2 : ∀ c, c < 7 → lineSize7 K dir2 c ≠ 0 := by
    intro c hc h0
    have hge : 1 ≤ nClass 0 dir2 := by
      have hsub : natSum 7 (fun c' => if c = c' then 1 else 0) ≤ nClass 0 dir2 := by
        refine natSum_le (fun c' _ => ?_)
        by_cases hcc : c = c'
        · rw [ite_pos hcc, ← hcc, ite_pos h0]; exact Nat.le_refl 1
        · rw [ite_neg hcc]; exact Nat.zero_le _
      rw [natSum_eq_single hc 1] at hsub
      exact hsub
    omega
  -- Every exterior point Q = (x, y) ∈ L2 \ K lies on at most ONE 0-line!
  have hd0_le_1 : ∀ x, x < 7 → ∀ y, y < 7 →
      onLine7 dir2 c2 x y = true → K x y = false →
      natSum 8 (fun dir => if lineSize7 K dir (lineOf7 dir x y) = 0 then 1 else 0) ≤ 1 := by
    intro x hx y hy hon hKfalse
    have hpen := pencil_sum_all_pts7 K hx hy
    rw [h23, hKfalse] at hpen
    have hdef_Q : natSum 8 (fun dir => 4 - lineSize7 K dir (lineOf7 dir x y)) = 9 := by
      have hadd : natSum 8 (fun dir => (4 - lineSize7 K dir (lineOf7 dir x y)) + lineSize7 K dir (lineOf7 dir x y)) = 32 := by
        have := natSum_congr (n := 8)
          (f := fun dir => (4 - lineSize7 K dir (lineOf7 dir x y)) + lineSize7 K dir (lineOf7 dir x y))
          (g := fun _ => 4)
          (fun dir hd => Nat.sub_add_cancel (hline_le dir (lineOf7 dir x y) hd (lineOf7_lt dir x y)))
        rw [this, natSum_const]
      rw [natSum_add] at hadd
      have hb0 : b2n false = 0 := rfl
      rw [hb0] at hpen
      omega
    have hc2_eq : c2 = lineOf7 dir2 x y := by
      have := onLine7_iff_lineOf7 hdir2 hc2 hx hy
      rw [hon] at this
      exact of_decide_eq_true this.symm
    have hle_sum :
        natSum 8 (fun dir => (if lineSize7 K dir (lineOf7 dir x y) = 0 then 4 else 0) +
                             (if dir2 = dir then 2 else 0)) ≤ 9 := by
      rw [← hdef_Q]
      refine natSum_le (fun dir hd => ?_)
      by_cases hed : dir2 = dir
      · rw [ite_pos hed, ← hed, ← hc2_eq, hL2_size]; decide
      · rw [ite_neg hed, Nat.add_zero]
        by_cases h0 : lineSize7 K dir (lineOf7 dir x y) = 0
        · rw [ite_pos h0, h0]; decide
        · rw [ite_neg h0]; exact Nat.zero_le _
    rw [natSum_add, natSum_eq_single hdir2 2] at hle_sum
    have h4 : 4 * natSum 8 (fun dir => if lineSize7 K dir (lineOf7 dir x y) = 0 then 1 else 0) =
              natSum 8 (fun dir => if lineSize7 K dir (lineOf7 dir x y) = 0 then 4 else 0) := by
      rw [← natSum_mul_left]
      refine natSum_congr (fun dir _ => ?_)
      by_cases h0 : lineSize7 K dir (lineOf7 dir x y) = 0 <;> simp [h0]
    omega
  -- Count pairs (0-line (dir0, c0), point Q ∈ L2 \ K lying on it):
  -- Lower bound = tCount 0 = 6 (each 0-line has dir0 ≠ dir2, so meets L2 in a point of L2 \ K);
  -- Upper bound ≤ |L2 \ K| = 7 - 2 = 5 (each Q ∈ L2 \ K lies on ≤ 1 0-line)!
  let inc : Nat → Nat → Nat → Nat → Nat := fun dir c x y =>
    if onLine7 dir2 c2 x y && (!K x y) && onLine7 dir c x y && decide (lineSize7 K dir c = 0)
    then 1 else 0
  have hlower6 : 6 ≤ natSum 8 (fun dir => natSum 7 (fun c =>
      natSum 7 (fun x => natSum 7 (fun y => inc dir c x y)))) := by
    rw [← ht0_6]
    dsimp only [tCount, nClass]
    refine natSum_le (fun dir hd => natSum_le (fun c hc => ?_))
    by_cases h0 : lineSize7 K dir c = 0
    · rw [ite_pos h0]
      have hne : dir ≠ dir2 := by
        intro heq; rw [heq] at h0; exact hno0_dir2 c hc h0
      obtain ⟨hxI, hyI, hon1, hon2⟩ := interPt7_on_both hd hc hdir2 hc2 hne
      let xi := interX7 dir c dir2 c2
      let yi := interY7 dir c dir2 c2
      -- Since (xi, yi) lies on the 0-line (dir, c), K xi yi MUST be false!
      have hKfalse : K xi yi = false := by
        cases hKv : K xi yi
        · rfl
        · exfalso
          have hge1 : 1 ≤ lineSize7 K dir c := by
            unfold lineSize7
            have h1 : natSum 7 (fun x => if xi = x then 1 else 0) ≤
                      natSum 7 (fun x => natSum 7 (fun y => if onLine7 dir c x y then b2n (K x y) else 0)) := by
              refine natSum_le (fun x _ => ?_)
              by_cases hxx : xi = x
              · rw [ite_pos hxx, ← hxx]
                have h2 : natSum 7 (fun y => if yi = y then 1 else 0) ≤
                          natSum 7 (fun y => if onLine7 dir c xi y then b2n (K xi y) else 0) := by
                  refine natSum_le (fun y _ => ?_)
                  by_cases hyy : yi = y
                  · rw [ite_pos hyy, ← hyy, ite_pos hon1, hKv]; decide
                  · rw [ite_neg hyy]; exact Nat.zero_le _
                rw [natSum_eq_single hyI 1] at h2
                exact h2
              · rw [ite_neg hxx]; exact Nat.zero_le _
            rw [natSum_eq_single hxI 1] at h1
            exact h1
          omega
      have hge1 : natSum 7 (fun x => if xi = x then 1 else 0) ≤
                  natSum 7 (fun x => natSum 7 (fun y => inc dir c x y)) := by
        refine natSum_le (fun x _ => ?_)
        by_cases hxx : xi = x
        · rw [ite_pos hxx, ← hxx]
          have h2 : natSum 7 (fun y => if yi = y then 1 else 0) ≤
                    natSum 7 (fun y => inc dir c xi y) := by
            refine natSum_le (fun y _ => ?_)
            by_cases hyy : yi = y
            · rw [ite_pos hyy, ← hyy]
              dsimp only [inc]
              rw [hon2, hKfalse, hon1]
              simp [h0]
            · rw [ite_neg hyy]; exact Nat.zero_le _
          rw [natSum_eq_single hyI 1] at h2
          exact h2
        · rw [ite_neg hxx]; exact Nat.zero_le _
      rw [natSum_eq_single hxI 1] at hge1
      exact hge1
    · rw [ite_neg h0]; exact Nat.zero_le _
  have hupper5 : natSum 8 (fun dir => natSum 7 (fun c =>
      natSum 7 (fun x => natSum 7 (fun y => inc dir c x y)))) ≤ 5 := by
    -- Swap sums so outer is (x, y) and inner is (dir, c)!
    have hswap1 :
        natSum 8 (fun dir => natSum 7 (fun c => natSum 7 (fun x => natSum 7 (fun y => inc dir c x y)))) =
        natSum 7 (fun x => natSum 7 (fun y => natSum 8 (fun dir => natSum 7 (fun c => inc dir c x y)))) := by
      have h1 : ∀ dir,
          natSum 7 (fun c => natSum 7 (fun x => natSum 7 (fun y => inc dir c x y))) =
          natSum 7 (fun x => natSum 7 (fun y => natSum 7 (fun c => inc dir c x y))) := by
        intro dir
        rw [natSum_swap]
        refine natSum_congr (fun x _ => ?_)
        rw [natSum_swap]
      rw [natSum_congr (fun dir _ => h1 dir), natSum_swap]
      refine natSum_congr (fun x _ => ?_)
      rw [natSum_swap]
    rw [hswap1]
    have hpt_le : ∀ x, x < 7 → ∀ y, y < 7 →
        natSum 8 (fun dir => natSum 7 (fun c => inc dir c x y)) ≤
        if onLine7 dir2 c2 x y && (!K x y) then 1 else 0 := by
      intro x hx y hy
      by_cases hQ : onLine7 dir2 c2 x y = true ∧ K x y = false
      · have hcond : (onLine7 dir2 c2 x y && (!K x y)) = true := by simp [hQ.1, hQ.2]
        rw [ite_pos hcond]
        have heq_d0 :
            natSum 8 (fun dir => natSum 7 (fun c => inc dir c x y)) =
            natSum 8 (fun dir => if lineSize7 K dir (lineOf7 dir x y) = 0 then 1 else 0) := by
          refine natSum_congr (fun dir hd => ?_)
          have hc1 : natSum 7 (fun c => inc dir c x y) =
                     natSum 7 (fun c => if lineOf7 dir x y = c then
                       (if lineSize7 K dir (lineOf7 dir x y) = 0 then 1 else 0) else 0) := by
            refine natSum_congr (fun c hc => ?_)
            dsimp only [inc]
            rw [hQ.1, hQ.2, onLine7_iff_lineOf7 hd hc hx hy]
            by_cases hce : lineOf7 dir x y = c
            · rw [ite_pos hce, ← hce]
              by_cases h0 : lineSize7 K dir (lineOf7 dir x y) = 0 <;> simp [h0]
            · have hne : c ≠ lineOf7 dir x y := fun h => hce h.symm
              rw [ite_neg hce]; simp [hne]
          rw [hc1, natSum_eq_single (lineOf7_lt dir x y)]
        rw [heq_d0]
        exact hd0_le_1 x hx y hy hQ.1 hQ.2
      · have hcond : (onLine7 dir2 c2 x y && (!K x y)) = false := by
          cases h1 : onLine7 dir2 c2 x y <;> cases h2 : K x y
          · rfl
          · rfl
          · exfalso; exact hQ ⟨h1, h2⟩
          · rfl
        rw [ite_neg (by simp [hcond])]
        have hz : ∀ dir, dir < 8 → natSum 7 (fun c => inc dir c x y) = 0 := by
          intro dir _
          have := natSum_congr (n := 7) (f := fun c => inc dir c x y) (g := fun _ => 0)
            (fun c _ => by dsimp only [inc]; rw [hcond]; rfl)
          rw [this, natSum_const, Nat.mul_zero]
        rw [natSum_congr hz, natSum_const, Nat.mul_zero]
        exact Nat.le_refl 0
    have hle5 :
        natSum 7 (fun x => natSum 7 (fun y => natSum 8 (fun dir => natSum 7 (fun c => inc dir c x y)))) ≤
        natSum 7 (fun x => natSum 7 (fun y => if onLine7 dir2 c2 x y && (!K x y) then 1 else 0)) :=
      natSum_le (fun x hx => natSum_le (fun y hy => hpt_le x hx y hy))
    -- Compute |L2 \ K| = |L2| - |L2 ∩ K| = 7 - 2 = 5!
    have hL2_comp :
        natSum 7 (fun x => natSum 7 (fun y => if onLine7 dir2 c2 x y && (!K x y) then 1 else 0)) +
        lineSize7 K dir2 c2 = 7 := by
      unfold lineSize7
      rw [← natSum_add]
      have h1 : ∀ x, x < 7 →
          natSum 7 (fun y => if onLine7 dir2 c2 x y && (!K x y) then 1 else 0) +
          natSum 7 (fun y => if onLine7 dir2 c2 x y then b2n (K x y) else 0) =
          natSum 7 (fun y => if onLine7 dir2 c2 x y then 1 else 0) := by
        intro x _
        rw [← natSum_add]
        refine natSum_congr (fun y _ => ?_)
        cases onLine7 dir2 c2 x y <;> cases K x y <;> decide
      rw [natSum_congr h1]
      -- Total points on L(dir2, c2) is 7 (same as lineSize7 of the all-true function!)
      have hall := lineSize7_eq_lineCardFp2 (fun _ _ => true) hdir2 hc2
      have htot7 : lineSize7 (fun _ _ => true) dir2 c2 = 7 := by
        have hb1 : b2n true = 1 := rfl
        by_cases hlt : dir2 < 7
        · rw [hall.1 hlt]; unfold lineCardFp2; simp only [hb1]; rw [natSum_const, Nat.mul_one]
        · rw [hall.2 (by omega)]; unfold lineCardFp2; simp only [hb1]; rw [natSum_const, Nat.mul_one]
      simpa [lineSize7, b2n] using htot7
    omega
  omega

/-- **Complete Pure-Kernel Upper Bound `r_5(F_7^2) ≤ 22`:**
    Every 5-AP-free subset of `F_7^2` has size at most `22`. -/
theorem r5_F7_sq_upper (A : Nat → Nat → Bool) (hfree : IsKAPFreeFp2 5 7 A) :
    cardFp2 7 A ≤ 22 := by
  by_cases hle : cardFp2 7 A ≤ 22
  · exact hle
  · exfalso
    have harc : IsArcFp2 7 4 A := (all_prime_p_minus_2_ap_iff_arc isPrime_7 (by decide) A).mp hfree
    obtain ⟨K, hKarc, hK23⟩ := shrink_arc7_to_23 A harc (by omega)
    exact no_23_4_arc_AG2_7 K hKarc hK23

/-- Explicit 22-point `(22, 4)`-arc in `AG(2, 7)` (0 5-APs). -/
def witF7Points : List (Nat × Nat) :=
  [(0, 0), (0, 4), (0, 5), (0, 6),
   (1, 1), (1, 3), (1, 5), (1, 6),
   (3, 2), (3, 4), (3, 5), (3, 6),
   (4, 0), (4, 2), (4, 4),
   (5, 0), (5, 1), (5, 3), (5, 4),
   (6, 1), (6, 2), (6, 3)]

def witF7 (x y : Nat) : Bool := witF7Points.contains (x % 7, y % 7)

theorem witF7_card : cardFp2 7 witF7 = 22 := by decide

theorem witF7_canonical_lines_le_4 :
    ∀ dir c : Nat, dir < 8 → c < 7 → lineSize7 witF7 dir c ≤ 4 := by
  intro dir c hd hc
  have hfin : ∀ d : Fin 8, ∀ c' : Fin 7, lineSize7 witF7 d.val c'.val ≤ 4 := by decide
  exact hfin ⟨dir, hd⟩ ⟨c, hc⟩

/-- Any parametric affine line in `F_7^2` has the same cardinality as one of the 56 canonical lines. -/
theorem lineCardFp2_eq_canonical7 (A : Nat → Nat → Bool) (x y dx dy : Nat)
    (hdir : dx % 7 ≠ 0 ∨ dy % 7 ≠ 0) :
    ∃ dir c, dir < 8 ∧ c < 7 ∧ lineCardFp2 7 A x y dx dy = lineSize7 A dir c := by
  by_cases hdx0 : dx % 7 = 0
  · -- Vertical line: x ≡ x % 7 (mod 7), dy % 7 ≠ 0!
    have hdy0 : dy % 7 ≠ 0 := by cases hdir with | inl h => exact absurd hdx0 h | inr h => exact h
    refine ⟨7, x % 7, by decide, Nat.mod_lt _ (by decide), ?_⟩
    rw [(lineSize7_eq_lineCardFp2 A (by decide) (Nat.mod_lt x (by decide))).2 rfl]
    unfold lineCardFp2
    have hre := (natSum_reindex_of_inj (fun t _ => Nat.mod_lt _ (by decide))
      (affine_mul_mod_inj isPrime_7 y (dy % 7) (by omega) (Nat.mod_lt _ (by decide)))
      (fun u => b2n (A (x % 7) u)))
    have hlhs : natSum 7 (fun t => b2n (A ((x + t * dx) % 7) ((y + t * dy) % 7))) =
                natSum 7 (fun t => b2n (A (x % 7) ((y + (dy % 7) * t) % 7))) := by
      refine natSum_congr (fun t _ => ?_)
      have ex : (x + t * dx) % 7 = x % 7 := by
        rw [Nat.add_mod, Nat.mul_mod, hdx0, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
      have ey : (y + t * dy) % 7 = (y + (dy % 7) * t) % 7 := by
        rw [Nat.add_mod y (t * dy), Nat.add_mod y ((dy % 7) * t),
            Nat.mul_comm t dy, Nat.mod_mul_mod]
      rw [ex, ey]
    have hrhs : natSum 7 (fun t => b2n (A ((x % 7 + t * 0) % 7) ((0 + t * 1) % 7))) =
                natSum 7 (fun u => b2n (A (x % 7) u)) := by
      refine natSum_congr (fun t ht => ?_)
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_mod, Nat.zero_add, Nat.mul_one, Nat.mod_eq_of_lt ht]
    rw [hlhs, hrhs, hre]
  · -- Non-vertical line: slope s = ((dy % 7) * inv7 (dx % 7)) % 7, intercept c = lineOf7 s (x % 7) (y % 7)!
    let s : Nat := ((dy % 7) * inv7 (dx % 7)) % 7
    let c : Nat := lineOf7 s (x % 7) (y % 7)
    have hs : s < 7 := Nat.mod_lt _ (by decide)
    have hc : c < 7 := lineOf7_lt s (x % 7) (y % 7)
    refine ⟨s, c, by omega, hc, ?_⟩
    rw [(lineSize7_eq_lineCardFp2 A (by omega) hc).1 hs]
    unfold lineCardFp2
    have hre := natSum_reindex_of_inj (fun t _ => Nat.mod_lt _ (by decide))
      (affine_mul_mod_inj isPrime_7 x (dx % 7) (by omega) (Nat.mod_lt _ (by decide)))
      (fun u => b2n (A u ((c + u * s) % 7)))
    have hrhs : natSum 7 (fun t => b2n (A ((0 + t * 1) % 7) ((c + t * s) % 7))) =
                natSum 7 (fun u => b2n (A u ((c + u * s) % 7))) := by
      refine natSum_congr (fun t ht => ?_)
      rw [Nat.zero_add, Nat.mul_one, Nat.mod_eq_of_lt ht]
    rw [hrhs, ← hre]
    refine natSum_congr (fun t _ => ?_)
    have ex : (x + t * dx) % 7 = (x + (dx % 7) * t) % 7 := by
      rw [Nat.add_mod x (t * dx), Nat.add_mod x ((dx % 7) * t),
          Nat.mul_comm t dx, Nat.mod_mul_mod]
    have ey : (y + t * dy) % 7 = (c + ((x + (dx % 7) * t) % 7) * s) % 7 := by
      have hfin : ∀ x' y' dx' dy' t' : Nat,
          x' < 7 → y' < 7 → 0 < dx' → dx' < 7 → dy' < 7 → t' < 7 →
          (y' + t' * dy') % 7 =
          (lineOf7 ((dy' * inv7 dx') % 7) x' y' +
           ((x' + dx' * t') % 7) * ((dy' * inv7 dx') % 7)) % 7 := by
        intro x' y' dx' dy' t' hx' hy' hdx1 hdx2 hdy' ht'
        let s' := (dy' * inv7 dx') % 7
        have hs'_lt : s' < 7 := Nat.mod_lt _ (by decide)
        have hsdx : (dx' * s') % 7 = dy' := by
          have hinv : ∀ a : Fin 7, 0 < a.val → (a.val * inv7 a.val) % 7 = 1 := by decide
          dsimp only [s']
          rw [Nat.mul_mod_mod]
          have hre2 : dx' * (dy' * inv7 dx') = dy' * (dx' * inv7 dx') := by ac_rfl
          rw [hre2, Nat.mul_mod, hinv ⟨dx', hdx2⟩ hdx1, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hdy']
        have hline_pt : (lineOf7 s' x' y' + x' * s') % 7 = y' := by
          unfold lineOf7
          rw [ite_pos hs'_lt, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy', Nat.mod_add_mod]
          have h7x : y' + (7 - s') * x' + x' * s' = y' + x' * 7 := by
            have : (7 - s') * x' + s' * x' = 7 * x' := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            rw [Nat.mul_comm x' s']; omega
          rw [h7x, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy']
        have hright : (lineOf7 s' x' y' + ((x' + dx' * t') % 7) * s') % 7 = (y' + t' * dy') % 7 := by
          calc (lineOf7 s' x' y' + ((x' + dx' * t') % 7) * s') % 7
              = (lineOf7 s' x' y' + (x' + dx' * t') * s') % 7 := by
                  rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
            _ = ((lineOf7 s' x' y' + x' * s') + t' * (dx' * s')) % 7 := by
                  congr 1; rw [Nat.add_mul, ← Nat.add_assoc]; congr 1; ac_rfl
            _ = (y' + t' * dy') % 7 := by
                  rw [Nat.add_mod (lineOf7 s' x' y' + x' * s'), hline_pt,
                      Nat.mul_mod t' (dx' * s'), hsdx, Nat.mod_eq_of_lt ht',
                      Nat.add_mod_mod]
        exact hright.symm
      have hl : (y + t * dy) % 7 = (y % 7 + (t % 7) * (dy % 7)) % 7 := by
        rw [Nat.add_mod y (t * dy), Nat.add_mod (y % 7) ((t % 7) * (dy % 7)),
            Nat.mod_mod, Nat.mul_mod t dy, Nat.mul_mod (t % 7) (dy % 7),
            Nat.mod_mod t, Nat.mod_mod dy]
      have hr : (c + ((x + (dx % 7) * t) % 7) * s) % 7 =
                (lineOf7 ((dy % 7 * inv7 (dx % 7)) % 7) (x % 7) (y % 7) +
                 ((x % 7 + dx % 7 * (t % 7)) % 7) * ((dy % 7 * inv7 (dx % 7)) % 7)) % 7 := by
        dsimp only [c, s]
        have hxmod : (x + dx % 7 * t) % 7 = (x % 7 + dx % 7 * (t % 7)) % 7 := by
          rw [Nat.add_mod x (dx % 7 * t), Nat.add_mod (x % 7) (dx % 7 * (t % 7)),
              Nat.mod_mod, Nat.mul_mod_mod]
        rw [hxmod]
      rw [hl, hr]
      exact hfin (x % 7) (y % 7) (dx % 7) (dy % 7) (t % 7)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (by omega) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    rw [ex, ey]

theorem witF7_arc : IsArcFp2 7 4 witF7 := by
  intro x y dx dy hdir
  obtain ⟨dir, c, hdir', hc', heq⟩ := lineCardFp2_eq_canonical7 witF7 x y dx dy hdir
  rw [heq]
  exact witF7_canonical_lines_le_4 dir c hdir' hc'

theorem witF7_5ap_free : IsKAPFreeFp2 5 7 witF7 :=
  (all_prime_p_minus_2_ap_iff_arc isPrime_7 (by decide) witF7).mpr witF7_arc

/-- **World-First Complete Pure-Kernel Theorem `r_5(F_7^2) = 22`:**
    Both lower bound (explicit 22-point witness) and upper bound (elementary affine double-counting)
    proved directly from `IsKAPFreeFp2 5 7` with zero `sorry`, zero `native_decide`, zero external oracle. -/
theorem r5_F7_sq_exact_22 :
    (IsKAPFreeFp2 5 7 witF7 ∧ cardFp2 7 witF7 = 22) ∧
    (∀ A : Nat → Nat → Bool, IsKAPFreeFp2 5 7 A → cardFp2 7 A ≤ 22) :=
  ⟨⟨witF7_5ap_free, witF7_card⟩, r5_F7_sq_upper⟩

end Wave9Suite.AllPrimeAG2
