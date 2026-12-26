import Wave9Suite.Core
import Wave9Suite.AllKDFlowDuality

/-!
# Pillar 5: Quantitative Erdős Problem #3 ↔ #142 Bridge (Exact Rational Abel Summation & D-Flow Transfer)

Zero-Mathlib Lean 4.36.0 formalization of:
1. Exact Discrete Summation by Parts (`discrete_abel_summation_exact`) in exact rationals `QRat`.
2. Exact Dyadic Reciprocal Decomposition (`harmonicSum_two_pow_eqv`, `dyadicBlock_le_density`).
3. Sharp Quantitative Summability Criteria for Erdős Problem #3:
   - `single_log_rate_summable`: dyadic density `≤ C / m^2` (`r_k(N) ≪ N / (log N)^2`) forces
     `∑_{n ∈ A, n < 2^M} 1/n ≤ 1 + 2 * C` for ALL `M`.
   - `double_log_rate_summable`: sharper `r_k(N) ≪ N / (log N · (log log N)^2)` dyadic density
     `≤ C / (m * (⌊log_2 m⌋ + 1)^2)` STILL forces `∑_{n ∈ A, n < 2^(2^R)} 1/n ≤ 1 + 2 * C` for ALL `R`!
4. Sharp Criticality Separation (`log_density_diverges_unbounded`):
   an explicit `Θ(1 / log N)` set whose reciprocal partial sums exceed `R / 8` for every `R`
   (proving `O(N / log N)` is strictly insufficient for Erdős #3).
5. Direct Pillar-1 → Pillar-5 Conditional Transfer (`dflow_summability_implies_erdos3`):
   connecting `AllKDFlow.all_k_dflow_upper_lift` directly to uniform reciprocal-sum bounds on
   arbitrary `k`-AP-free subsets of `ℕ⁺`.

**Honest Epistemic Boundary:** Both Erdős Problem #3 and Erdős Problem #142 remain **OPEN WORLDWIDE**.
The decay hypothesis in `dflow_summability_implies_erdos3` is an explicit theorem premise.
-/

namespace Wave9Suite.QuantitativeErdos3

open Wave9Suite.AllKDFlow

/-! ### Exact Rational Finite Summation (`qratSum`) -/

def qratSum (n : Nat) (f : Nat → QRat) : QRat :=
  match n with
  | 0 => QRat.ofNat 0
  | m + 1 => qratSum m f + f m

theorem qratSum_zero (f : Nat → QRat) : qratSum 0 f = QRat.ofNat 0 := rfl

theorem qratSum_succ (n : Nat) (f : Nat → QRat) :
    qratSum (n + 1) f = qratSum n f + f n := rfl

theorem qratSum_le {n : Nat} {f g : Nat → QRat} (h : ∀ i, i < n → f i ≤ g i) :
    qratSum n f ≤ qratSum n g := by
  induction n with
  | zero => exact QRat.le_refl _
  | succ m ih =>
    simp only [qratSum_succ]
    exact QRat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem qratSum_eqv_congr {n : Nat} {f g : Nat → QRat} (h : ∀ i, i < n → QRat.eqv (f i) (g i)) :
    QRat.eqv (qratSum n f) (qratSum n g) := by
  induction n with
  | zero => exact QRat.eqv_refl _
  | succ m ih =>
    simp only [qratSum_succ]
    exact QRat.eqv_add_cancel (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem qratSum_split (a b : Nat) (f : Nat → QRat) :
    QRat.eqv (qratSum (a + b) f) (qratSum a f + qratSum b (fun i => f (a + i))) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, qratSum_zero]
    exact QRat.eqv_symm (QRat.add_zero_eqv _)
  | succ k ih =>
    rw [Nat.add_succ, qratSum_succ, qratSum_succ]
    have h1 := QRat.eqv_add_cancel ih (QRat.eqv_refl (f (a + k)))
    exact QRat.eqv_trans h1 (QRat.add_assoc_eqv _ _ _)

theorem qratSum_telescope (n : Nat) (V : Nat → QRat) :
    QRat.eqv (qratSum n (fun i => V i - V (i + 1))) (V 0 - V n) := by
  induction n with
  | zero =>
    show (0 : Int) * ((V 0).den * (V 0).den : Nat) =
         ((V 0).num * ((V 0).den : Int) - (V 0).num * ((V 0).den : Int)) * 1
    omega
  | succ m ih =>
    rw [qratSum_succ]
    have h1 := QRat.eqv_add_cancel ih (QRat.eqv_refl (V m - V (m + 1)))
    exact QRat.eqv_trans h1 (QRat.add_sub_eqv (V 0) (V m) (V (m + 1)))

theorem qrat_mul_add_right_eqv (a b c : QRat) : QRat.eqv ((a + b) * c) (a * c + b * c) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * c.num) * (((a.den * c.den) * (b.den * c.den) : Nat) : Int) =
       ((a.num * c.num) * ((b.den * c.den : Nat) : Int) + (b.num * c.num) * ((a.den * c.den : Nat) : Int)) *
       (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have t1 : a.num * (b.den : Int) * c.num * ((a.den : Int) * (c.den : Int) * ((b.den : Int) * (c.den : Int))) =
            a.num * c.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have t2 : b.num * (a.den : Int) * c.num * ((a.den : Int) * (c.den : Int) * ((b.den : Int) * (c.den : Int))) =
            b.num * c.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  rw [t1, t2]

theorem qrat_mul_sub_left_eqv (a b c : QRat) : QRat.eqv (a * (b - c)) (a * b - a * c) := by
  show (a.num * (b.num * (c.den : Int) - c.num * (b.den : Int))) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       ((a.num * b.num) * ((a.den * c.den : Nat) : Int) - (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
       ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_sub, Int.sub_mul]
  have t1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  have t2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  rw [t1, t2]

theorem qrat_add_comm_eqv (a b : QRat) : QRat.eqv (a + b) (b + a) := by
  show (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
       (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Nat.mul_comm b.den a.den, Int.add_comm]

theorem qrat_eqv_mul_cancel {a b c d : QRat} (h1 : QRat.eqv a b) (h2 : QRat.eqv c d) :
    QRat.eqv (a * c) (b * d) := by
  show (a.num * c.num) * ((b.den * d.den : Nat) : Int) = (b.num * d.num) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have e1 : a.num * c.num * ((b.den : Int) * (d.den : Int)) = (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by ac_rfl
  have e2 : b.num * d.num * ((a.den : Int) * (c.den : Int)) = (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by ac_rfl
  rw [e1, e2, h1, h2]

theorem qrat_mul_zero_eqv (a : QRat) : QRat.eqv (QRat.ofNat 0 * a) (QRat.ofNat 0) := by
  show (0 * a.num) * 1 = 0 * ((1 * a.den : Nat) : Int)
  simp

theorem qrat_eqv_le_of_eqv {a b c : QRat} (h1 : QRat.eqv a b) (h2 : b ≤ c) : a ≤ c :=
  QRat.le_trans (QRat.le_of_eqv h1) h2

theorem qrat_le_of_le_eqv {a b c : QRat} (h1 : a ≤ b) (h2 : QRat.eqv b c) : a ≤ c :=
  QRat.le_trans h1 (QRat.le_of_eqv h2)

/-- **Exact Discrete Abel Summation by Parts (`QRat`):**
    For EVERY sequence `a : Nat → QRat`, weight `w : Nat → QRat`, and `N : Nat`:
    `∑_{i=0}^{N} a_i w_i ≡ (∑_{i=0}^{N} a_i) w_N + ∑_{i=0}^{N-1} (∑_{j=0}^{i} a_j) (w_i - w_{i+1})`. -/
theorem discrete_abel_summation_exact (a w : Nat → QRat) (N : Nat) :
    QRat.eqv
      (qratSum (N + 1) (fun i => a i * w i))
      (qratSum (N + 1) a * w N +
       qratSum N (fun i => qratSum (i + 1) a * (w i - w (i + 1)))) := by
  induction N with
  | zero =>
    simp only [qratSum_succ, qratSum_zero]
    have hL : QRat.eqv (QRat.ofNat 0 + a 0 * w 0) (a 0 * w 0) := QRat.zero_add_eqv _
    have hR1 : QRat.eqv ((QRat.ofNat 0 + a 0) * w 0) (a 0 * w 0) :=
      qrat_eqv_mul_cancel (QRat.zero_add_eqv _) (QRat.eqv_refl _)
    have hR2 : QRat.eqv ((QRat.ofNat 0 + a 0) * w 0 + QRat.ofNat 0) (a 0 * w 0) :=
      QRat.eqv_trans (QRat.add_zero_eqv _) hR1
    exact QRat.eqv_trans hL (QRat.eqv_symm hR2)
  | succ m ih =>
    rw [qratSum_succ (m + 1) (fun i => a i * w i)]
    let Pm : QRat := qratSum (m + 1) a
    let Sm : QRat := qratSum m (fun i => qratSum (i + 1) a * (w i - w (i + 1)))
    -- LHS ≡ (Pm * w m + Sm) + a (m + 1) * w (m + 1)
    have h1 := QRat.eqv_add_cancel ih (QRat.eqv_refl (a (m + 1) * w (m + 1)))
    -- Split Pm * w m ≡ Pm * (w m - w (m + 1)) + Pm * w (m + 1)
    have hsplit : QRat.eqv (Pm * w m) (Pm * (w m - w (m + 1)) + Pm * w (m + 1)) := by
      have ha := qrat_eqv_mul_cancel (QRat.eqv_refl Pm) (QRat.eqv_symm (QRat.sub_add_cancel_eqv (w m) (w (m + 1))))
      have hb : QRat.eqv (Pm * ((w m - w (m + 1)) + w (m + 1)))
                         (Pm * (w m - w (m + 1)) + Pm * w (m + 1)) := by
        have hc := qrat_mul_add_right_eqv (w m - w (m + 1)) (w (m + 1)) Pm
        -- Direct comm check for left distributivity:
        show (Pm.num * (((w m - w (m + 1)).num * (w (m + 1)).den + (w (m + 1)).num * (w m - w (m + 1)).den))) *
             (((Pm.den * (w m - w (m + 1)).den) * (Pm.den * (w (m + 1)).den) : Nat) : Int) =
             ((Pm.num * (w m - w (m + 1)).num) * ((Pm.den * (w (m + 1)).den : Nat) : Int) +
              (Pm.num * (w (m + 1)).num) * ((Pm.den * (w m - w (m + 1)).den : Nat) : Int)) *
             ((Pm.den * ((w m - w (m + 1)).den * (w (m + 1)).den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
        have t1 : Pm.num * ((w m - w (m + 1)).num * ((w (m + 1)).den : Int)) *
                  ((Pm.den : Int) * ((w m - w (m + 1)).den : Int) * ((Pm.den : Int) * ((w (m + 1)).den : Int))) =
                  Pm.num * (w m - w (m + 1)).num * ((Pm.den : Int) * ((w (m + 1)).den : Int)) *
                  ((Pm.den : Int) * (((w m - w (m + 1)).den : Int) * ((w (m + 1)).den : Int))) := by ac_rfl
        have t2 : Pm.num * ((w (m + 1)).num * ((w m - w (m + 1)).den : Int)) *
                  ((Pm.den : Int) * ((w m - w (m + 1)).den : Int) * ((Pm.den : Int) * ((w (m + 1)).den : Int))) =
                  Pm.num * (w (m + 1)).num * ((Pm.den : Int) * ((w m - w (m + 1)).den : Int)) *
                  ((Pm.den : Int) * (((w m - w (m + 1)).den : Int) * ((w (m + 1)).den : Int))) := by ac_rfl
        rw [t1, t2]
      exact QRat.eqv_trans ha hb
    -- Combine Pm * w (m + 1) + a (m + 1) * w (m + 1) ≡ (Pm + a (m + 1)) * w (m + 1)
    have hcomb := QRat.eqv_symm (qrat_mul_add_right_eqv Pm (a (m + 1)) (w (m + 1)))
    -- Rearrange ((X + Y) + Sm) + Z ≡ (Y + Z) + (Sm + X)
    let X := Pm * (w m - w (m + 1))
    let Y := Pm * w (m + 1)
    let Z := a (m + 1) * w (m + 1)
    have hrearr : QRat.eqv (((X + Y) + Sm) + Z) ((Y + Z) + (Sm + X)) := by
      have s1 : QRat.eqv ((X + Y) + Sm) (Y + (Sm + X)) :=
        QRat.eqv_trans (QRat.eqv_add_cancel (qrat_add_comm_eqv X Y) (QRat.eqv_refl Sm))
          (QRat.eqv_trans (QRat.add_assoc_eqv Y X Sm)
            (QRat.eqv_add_cancel (QRat.eqv_refl Y) (qrat_add_comm_eqv X Sm)))
      have s2 : QRat.eqv (((X + Y) + Sm) + Z) ((Y + (Sm + X)) + Z) :=
        QRat.eqv_add_cancel s1 (QRat.eqv_refl Z)
      have s3 : QRat.eqv ((Y + (Sm + X)) + Z) (Y + (Z + (Sm + X))) :=
        QRat.eqv_trans (QRat.add_assoc_eqv Y (Sm + X) Z)
          (QRat.eqv_add_cancel (QRat.eqv_refl Y) (qrat_add_comm_eqv (Sm + X) Z))
      have s4 : QRat.eqv (Y + (Z + (Sm + X))) ((Y + Z) + (Sm + X)) :=
        QRat.eqv_symm (QRat.add_assoc_eqv Y Z (Sm + X))
      exact QRat.eqv_trans s2 (QRat.eqv_trans s3 s4)
    have h2 : QRat.eqv ((Pm * w m + Sm) + Z) (((X + Y) + Sm) + Z) :=
      QRat.eqv_add_cancel (QRat.eqv_add_cancel hsplit (QRat.eqv_refl Sm)) (QRat.eqv_refl Z)
    have h3 : QRat.eqv ((Y + Z) + (Sm + X))
                       (qratSum (m + 2) a * w (m + 1) +
                        qratSum (m + 1) (fun i => qratSum (i + 1) a * (w i - w (i + 1)))) :=
      QRat.eqv_add_cancel hcomb (QRat.eqv_refl (Sm + X))
    exact QRat.eqv_trans h1 (QRat.eqv_trans h2 (QRat.eqv_trans hrearr h3))

/-! ### Part 2: Dyadic Reciprocal Sum & Telescoping Convergence Criteria -/

/-- Exact rational reciprocal sum `∑_{n=1}^{N} [A n] / n`. -/
def harmonicSum (N : Nat) (A : Nat → Bool) : QRat :=
  qratSum N (fun i => QRat.mkPos (b2n (A (i + 1)) : Int) (i + 1) (Nat.succ_pos i))

/-- Dyadic block reciprocal sum `∑_{n = 2^m}^{2^(m+1) - 1} [A n] / n`. -/
def dyadicBlock (m : Nat) (A : Nat → Bool) : QRat :=
  qratSum (2 ^ m) (fun j =>
    QRat.mkPos (b2n (A (2 ^ m + j)) : Int) (2 ^ m + j)
      (Nat.add_pos_left (Nat.two_pow_pos m) j))

/-- Count of elements of `A` in the dyadic block `[2^m, 2^(m+1))`. -/
def blockCount (m : Nat) (A : Nat → Bool) : Nat :=
  natSum (2 ^ m) (fun j => b2n (A (2 ^ m + j)))

theorem harmonicSum_two_pow_eqv (M : Nat) (A : Nat → Bool) :
    QRat.eqv (harmonicSum (2 ^ M - 1) A) (qratSum M (fun m => dyadicBlock m A)) := by
  induction M with
  | zero =>
    simp only [Nat.pow_zero, Nat.sub_self, harmonicSum, qratSum_zero]
    exact QRat.eqv_refl _
  | succ k ih =>
    unfold harmonicSum
    have hpow : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
      have hpos := Nat.two_pow_pos k
      rw [Nat.pow_succ]; omega
    rw [hpow, qratSum_succ]
    have hsp := qratSum_split (2 ^ k - 1) (2 ^ k)
      (fun i => QRat.mkPos (b2n (A (i + 1)) : Int) (i + 1) (Nat.succ_pos i))
    have htail :
        QRat.eqv
          (qratSum (2 ^ k) (fun j =>
            QRat.mkPos (b2n (A ((2 ^ k - 1) + j + 1)) : Int) ((2 ^ k - 1) + j + 1) (Nat.succ_pos _)))
          (dyadicBlock k A) := by
      unfold dyadicBlock
      refine qratSum_eqv_congr (fun j _ => ?_)
      have hidx : (2 ^ k - 1) + j + 1 = 2 ^ k + j := by
        have := Nat.two_pow_pos k; omega
      simp only [hidx]
      exact QRat.eqv_refl _
    exact QRat.eqv_trans hsp (QRat.eqv_add_cancel ih htail)

theorem qratSum_same_den (n d : Nat) (hd : 0 < d) (f : Nat → Nat) :
    QRat.eqv (qratSum n (fun i => QRat.mkPos (f i : Int) d hd))
             (QRat.mkPos (natSum n f : Int) d hd) := by
  induction n with
  | zero =>
    show (0 : Int) * (d : Int) = (0 : Int) * 1
    simp
  | succ m ih =>
    rw [qratSum_succ, natSum_succ]
    have h1 := QRat.eqv_add_cancel ih (QRat.eqv_refl (QRat.mkPos (f m : Int) d hd))
    have h2 : QRat.eqv
        (QRat.mkPos (natSum m f : Int) d hd + QRat.mkPos (f m : Int) d hd)
        (QRat.mkPos ((natSum m f + f m : Nat) : Int) d hd) := by
      show ((natSum m f : Int) * (d : Int) + (f m : Int) * (d : Int)) * (d : Int) =
           (((natSum m f + f m : Nat) : Int)) * ((d * d : Nat) : Int)
      rw [Int.natCast_add, Int.natCast_mul, ← Int.add_mul, Int.mul_assoc]
    exact QRat.eqv_trans h1 h2

/-- Every dyadic block reciprocal sum is bounded above by `blockCount m A / 2^m`. -/
theorem dyadicBlock_le_density (m : Nat) (A : Nat → Bool) :
    dyadicBlock m A ≤ QRat.mkPos (blockCount m A : Int) (2 ^ m) (Nat.two_pow_pos m) := by
  unfold dyadicBlock blockCount
  have hle : qratSum (2 ^ m) (fun j =>
      QRat.mkPos (b2n (A (2 ^ m + j)) : Int) (2 ^ m + j) (Nat.add_pos_left (Nat.two_pow_pos m) j)) ≤
      qratSum (2 ^ m) (fun j =>
      QRat.mkPos (b2n (A (2 ^ m + j)) : Int) (2 ^ m) (Nat.two_pow_pos m)) := by
    refine qratSum_le (fun j _ => ?_)
    show (b2n (A (2 ^ m + j)) : Int) * ((2 ^ m : Nat) : Int) ≤
         (b2n (A (2 ^ m + j)) : Int) * ((2 ^ m + j : Nat) : Int)
    have hnn : (0 : Int) ≤ (b2n (A (2 ^ m + j)) : Int) := Int.natCast_nonneg _
    have hden : ((2 ^ m : Nat) : Int) ≤ ((2 ^ m + j : Nat) : Int) := by omega
    exact Int.mul_le_mul_of_nonneg_left hden hnn
  exact qrat_le_of_le_eqv hle (qratSum_same_den (2 ^ m) (2 ^ m) (Nat.two_pow_pos m) (fun j => b2n (A (2 ^ m + j))))

/-- Clean dependent inverse-square term: `0` at `m = 0`, `C / m^2` for `m ≥ 1`. -/
def invSqTerm (C m : Nat) : QRat :=
  if hm : m = 0 then QRat.ofNat 0
  else QRat.mkPos (C : Int) (m * m) (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hm))

theorem invSqTerm_zero (C : Nat) : invSqTerm C 0 = QRat.ofNat 0 := by
  unfold invSqTerm; simp

theorem invSqTerm_pos (C m : Nat) (hm : 0 < m) :
    invSqTerm C m = QRat.mkPos (C : Int) (m * m) (Nat.mul_pos hm hm) := by
  unfold invSqTerm
  simp [Nat.ne_of_gt hm]

/-- Exact telescoping bound: `∑_{m=1}^{M-1} C / m^2 ≤ 2 * C` (for every `M ≥ 1`). -/
theorem inv_sq_sum_le_two (M C : Nat) :
    qratSum M (invSqTerm C) ≤ QRat.ofNat (2 * C) := by
  cases M with
  | zero =>
    show (0 : Int) * 1 ≤ ((2 * C : Nat) : Int) * 1; omega
  | succ k =>
    cases k with
    | zero =>
      rw [qratSum_succ, qratSum_zero, invSqTerm_zero]
      show (0 * 1 + 0 * 1 : Int) * 1 ≤ ((2 * C : Nat) : Int) * ((1 * 1 : Nat) : Int); omega
    | succ r =>
      have hsp := qratSum_split 2 r (invSqTerm C)
      have h2r : 2 + r = r + 1 + 1 := by omega
      rw [← h2r]
      apply qrat_eqv_le_of_eqv hsp
      have hhead : qratSum 2 (invSqTerm C) ≤ QRat.ofNat C := by
        rw [qratSum_succ, qratSum_succ, qratSum_zero, invSqTerm_zero, invSqTerm_pos C 1 Nat.zero_lt_one]
        show ((0 * 1 + 0 * 1) * ((1 * 1 : Nat) : Int) + (C : Int) * ((1 * 1 : Nat) : Int)) * 1 ≤
             (C : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
        omega
      let V : Nat → QRat := fun i => QRat.mkPos (C : Int) (i + 1) (Nat.succ_pos i)
      have htail_le :
          qratSum r (fun i => invSqTerm C (2 + i)) ≤
          qratSum r (fun i => V i - V (i + 1)) := by
        refine qratSum_le (fun i _ => ?_)
        rw [invSqTerm_pos C (2 + i) (by omega)]
        dsimp only [V]
        show (C : Int) * (((i + 1) * (i + 2) : Nat) : Int) ≤
             ((C : Int) * ((i + 2 : Nat) : Int) - (C : Int) * ((i + 1 : Nat) : Int)) *
             (((2 + i) * (2 + i) : Nat) : Int)
        have hdiff : (C : Int) * ((i + 2 : Nat) : Int) - (C : Int) * ((i + 1 : Nat) : Int) = (C : Int) := by
          have : ((i + 2 : Nat) : Int) = ((i + 1 : Nat) : Int) + 1 := by omega
          rw [this, Int.mul_add, Int.mul_one]; omega
        rw [hdiff]
        have hnn : (0 : Int) ≤ (C : Int) := Int.natCast_nonneg C
        have hden : (((i + 1) * (i + 2) : Nat) : Int) ≤ (((2 + i) * (2 + i) : Nat) : Int) := by
          have h1 : (i + 1) * (i + 2) ≤ (2 + i) * (2 + i) := by
            have h2 : i + 2 = 2 + i := by omega
            rw [h2]; exact Nat.mul_le_mul_right (2 + i) (by omega)
          exact Int.ofNat_le.mpr h1
        exact Int.mul_le_mul_of_nonneg_left hden hnn
      have htel : qratSum r (fun i => V i - V (i + 1)) ≤ QRat.ofNat C := by
        apply qrat_eqv_le_of_eqv (qratSum_telescope r V)
        dsimp only [V]
        show ((C : Int) * ((r + 1 : Nat) : Int) - (C : Int) * 1) * 1 ≤
             (C : Int) * ((1 * (r + 1) : Nat) : Int)
        rw [Nat.one_mul, Int.mul_one, Int.mul_one]
        have : (0 : Int) ≤ (C : Int) := Int.natCast_nonneg C
        omega
      have htot := QRat.add_le_add hhead (QRat.le_trans htail_le htel)
      have h2C : QRat.eqv (QRat.ofNat C + QRat.ofNat C) (QRat.ofNat (2 * C)) := by
        show ((C : Int) * 1 + (C : Int) * 1) * 1 = ((2 * C : Nat) : Int) * ((1 * 1 : Nat) : Int)
        omega
      exact qrat_le_of_le_eqv htot h2C

/-- **Quantitative Erdős #3 Single-Log Summability Theorem (`O(N / (log_2 N)^2)`):**
    If every dyadic block `m ≥ 1` satisfies `m^2 * blockCount m A ≤ C * 2^m`,
    then for EVERY `M ≥ 1`, `harmonicSum (2^M - 1) A ≤ 1 + 2 * C`. -/
theorem single_log_rate_summable {C : Nat} {A : Nat → Bool}
    (hrate : ∀ m, 1 ≤ m → m * m * blockCount m A ≤ C * 2 ^ m) (M : Nat) :
    harmonicSum (2 ^ M - 1) A ≤ QRat.ofNat (1 + 2 * C) := by
  apply qrat_eqv_le_of_eqv (harmonicSum_two_pow_eqv M A)
  cases M with
  | zero =>
    show (0 : Int) * 1 ≤ ((1 + 2 * C : Nat) : Int) * 1; omega
  | succ k =>
    have hsp := qratSum_split 1 k (fun m => dyadicBlock m A)
    have h1k : 1 + k = k + 1 := by omega
    rw [← h1k]
    apply qrat_eqv_le_of_eqv hsp
    have h0 : dyadicBlock 0 A ≤ QRat.ofNat 1 := by
      have hd := dyadicBlock_le_density 0 A
      apply QRat.le_trans hd
      show (blockCount 0 A : Int) * 1 ≤ (1 : Int) * ((2 ^ 0 : Nat) : Int)
      have hb : blockCount 0 A ≤ 1 := by
        unfold blockCount; simp [natSum]; unfold b2n; cases A 1 <;> decide
      omega
    have hhead : qratSum 1 (fun m => dyadicBlock m A) ≤ QRat.ofNat 1 :=
      qrat_eqv_le_of_eqv (QRat.zero_add_eqv _) h0
    have htail : qratSum k (fun i => dyadicBlock (1 + i) A) ≤
                 qratSum (1 + k) (invSqTerm C) := by
      have hsp2 := qratSum_split 1 k (invSqTerm C)
      apply qrat_le_of_le_eqv _ (QRat.eqv_symm hsp2)
      have hz0 : QRat.eqv (QRat.ofNat 0 + qratSum k (fun i => dyadicBlock (1 + i) A))
                          (qratSum k (fun i => dyadicBlock (1 + i) A)) := QRat.zero_add_eqv _
      apply qrat_eqv_le_of_eqv (QRat.eqv_symm hz0)
      apply QRat.add_le_add
      · rw [qratSum_succ, qratSum_zero, invSqTerm_zero]
        show (0 : Int) * ((1 * 1 : Nat) : Int) ≤ (0 * 1 + 0 * 1 : Int) * 1; omega
      · refine qratSum_le (fun i _ => ?_)
        rw [invSqTerm_pos C (1 + i) (by omega)]
        apply QRat.le_trans (dyadicBlock_le_density (1 + i) A)
        show (blockCount (1 + i) A : Int) * (((1 + i) * (1 + i) : Nat) : Int) ≤
             (C : Int) * ((2 ^ (1 + i) : Nat) : Int)
        have hle := hrate (1 + i) (by omega)
        have heq : blockCount (1 + i) A * ((1 + i) * (1 + i)) = (1 + i) * (1 + i) * blockCount (1 + i) A := by ac_rfl
        rw [← Int.natCast_mul, heq, ← Int.natCast_mul]
        exact Int.ofNat_le.mpr hle
    have htot := QRat.add_le_add hhead (QRat.le_trans htail (inv_sq_sum_le_two (1 + k) C))
    have hsum_eq : QRat.eqv (QRat.ofNat 1 + QRat.ofNat (2 * C)) (QRat.ofNat (1 + 2 * C)) := by
      show (1 * 1 + ((2 * C : Nat) : Int) * 1) * 1 = ((1 + 2 * C : Nat) : Int) * ((1 * 1 : Nat) : Int)
      omega
    exact qrat_le_of_le_eqv htot hsum_eq

/-- **Sharper Quantitative Erdős #3 Double-Log Summability Theorem (`O(N / (log N · (log log N)^2))`):**
    If every dyadic block `m ≥ 1` satisfies
    `m * (Nat.log2 m + 1)^2 * blockCount m A ≤ C * 2^m`,
    then for EVERY super-dyadic horizon `R`, `harmonicSum (2 ^ (2 ^ R) - 1) A ≤ 1 + 2 * C`! -/
theorem double_log_rate_summable {C : Nat} {A : Nat → Bool}
    (hrate : ∀ m, 1 ≤ m → m * (Nat.log2 m + 1) * (Nat.log2 m + 1) * blockCount m A ≤ C * 2 ^ m)
    (R : Nat) :
    harmonicSum (2 ^ (2 ^ R) - 1) A ≤ QRat.ofNat (1 + 2 * C) := by
  apply qrat_eqv_le_of_eqv (harmonicSum_two_pow_eqv (2 ^ R) A)
  -- Group m = 0 (dyadicBlock 0 ≤ 1) plus super-blocks r = 0..R-1 covering m ∈ [2^r, 2^(r+1))!
  have hsuper : ∀ K,
      QRat.eqv (qratSum (2 ^ K) (fun m => dyadicBlock m A))
               (dyadicBlock 0 A + qratSum K (fun r => qratSum (2 ^ r) (fun j => dyadicBlock (2 ^ r + j) A))) := by
    intro K
    induction K with
    | zero =>
      simp only [Nat.pow_zero, qratSum_succ, qratSum_zero]
      exact QRat.eqv_trans (QRat.zero_add_eqv _) (QRat.eqv_symm (QRat.add_zero_eqv _))
    | succ t ih =>
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
      rw [hpow, qratSum_succ]
      have hsp := qratSum_split (2 ^ t) (2 ^ t) (fun m => dyadicBlock m A)
      exact QRat.eqv_trans hsp
        (QRat.eqv_trans (QRat.eqv_add_cancel ih (QRat.eqv_refl _)) (QRat.add_assoc_eqv _ _ _))
  apply qrat_eqv_le_of_eqv (hsuper R)
  have h0 : dyadicBlock 0 A ≤ QRat.ofNat 1 := by
    apply QRat.le_trans (dyadicBlock_le_density 0 A)
    show (blockCount 0 A : Int) * 1 ≤ (1 : Int) * ((2 ^ 0 : Nat) : Int)
    have hb : blockCount 0 A ≤ 1 := by
      unfold blockCount; simp [natSum]; unfold b2n; cases A 1 <;> decide
    omega
  -- Bound each super-block r (2^r blocks with m = 2^r + j, Nat.log2 m = r) by C / (r + 1)^2!
  have hblk : ∀ r, r < R →
      qratSum (2 ^ r) (fun j => dyadicBlock (2 ^ r + j) A) ≤
      QRat.mkPos (C : Int) ((r + 1) * (r + 1)) (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r)) := by
    intro r _
    have hterm : ∀ j, j < 2 ^ r →
        dyadicBlock (2 ^ r + j) A ≤
        QRat.mkPos (C : Int) (2 ^ r * ((r + 1) * (r + 1)))
          (Nat.mul_pos (Nat.two_pow_pos r) (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r))) := by
      intro j hj
      let m := 2 ^ r + j
      have hm_ge : 2 ^ r ≤ m := Nat.le_add_right _ _
      have hm_pos : 1 ≤ m := by have := Nat.two_pow_pos r; omega
      -- Crucial: Nat.log2 m ≥ r (since 2^r ≤ m)!
      have hlog : r ≤ Nat.log2 m := by
        have hlt : ¬ (m < 2 ^ r) := by omega
        have := Nat.log2_lt (n := m) (k := r) (by omega)
        by_cases hr : Nat.log2 m < r
        · exact absurd (this.mp hr) hlt
        · omega
      apply QRat.le_trans (dyadicBlock_le_density m A)
      show (blockCount m A : Int) * ((2 ^ r * ((r + 1) * (r + 1)) : Nat) : Int) ≤
           (C : Int) * ((2 ^ m : Nat) : Int)
      have hr1 := hrate m hm_pos
      have hle_nat : blockCount m A * (2 ^ r * ((r + 1) * (r + 1))) ≤ C * 2 ^ m := by
        have h1 : 2 ^ r * ((r + 1) * (r + 1)) ≤ m * ((Nat.log2 m + 1) * (Nat.log2 m + 1)) := by
          exact Nat.mul_le_mul hm_ge (Nat.mul_le_mul (by omega) (by omega))
        have h2 : blockCount m A * (2 ^ r * ((r + 1) * (r + 1))) ≤
                  blockCount m A * (m * ((Nat.log2 m + 1) * (Nat.log2 m + 1))) :=
          Nat.mul_le_mul_left _ h1
        have heq : blockCount m A * (m * ((Nat.log2 m + 1) * (Nat.log2 m + 1))) =
                   m * (Nat.log2 m + 1) * (Nat.log2 m + 1) * blockCount m A := by ac_rfl
        omega
      rw [← Int.natCast_mul, ← Int.natCast_mul]
      exact Int.ofNat_le.mpr hle_nat
    have hsum_blk := qratSum_le hterm
    have hsame := qratSum_same_den (2 ^ r) (2 ^ r * ((r + 1) * (r + 1)))
      (Nat.mul_pos (Nat.two_pow_pos r) (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r)))
      (fun _ => C)
    apply QRat.le_trans (qrat_le_of_le_eqv hsum_blk hsame)
    rw [natSum_const]
    show ((2 ^ r * C : Nat) : Int) * (((r + 1) * (r + 1) : Nat) : Int) ≤
         (C : Int) * ((2 ^ r * ((r + 1) * (r + 1)) : Nat) : Int)
    simp only [Int.natCast_mul]
    have heq : ((2 ^ r : Nat) : Int) * (C : Int) * (((r + 1 : Nat) : Int) * ((r + 1 : Nat) : Int)) =
               (C : Int) * (((2 ^ r : Nat) : Int) * (((r + 1 : Nat) : Int) * ((r + 1 : Nat) : Int))) := by ac_rfl
    omega
  have hsum_R : qratSum R (fun r => qratSum (2 ^ r) (fun j => dyadicBlock (2 ^ r + j) A)) ≤
                QRat.ofNat (2 * C) := by
    have h1 := qratSum_le hblk
    have hshift : QRat.eqv
        (qratSum (1 + R) (invSqTerm C))
        (qratSum R (fun r => QRat.mkPos (C : Int) ((r + 1) * (r + 1))
          (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r)))) := by
      have hsp := qratSum_split 1 R (invSqTerm C)
      apply QRat.eqv_trans hsp
      have hz : QRat.eqv (qratSum 1 (invSqTerm C)) (QRat.ofNat 0) := by
        rw [qratSum_succ, qratSum_zero, invSqTerm_zero]
        show (0 * 1 + 0 * 1 : Int) * 1 = 0 * ((1 * 1 : Nat) : Int); omega
      have hcongr : QRat.eqv
          (qratSum R (fun r => invSqTerm C (1 + r)))
          (qratSum R (fun r => QRat.mkPos (C : Int) ((r + 1) * (r + 1))
            (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r)))) := by
        refine qratSum_eqv_congr (fun r _ => ?_)
        rw [invSqTerm_pos C (1 + r) (by omega)]
        show (C : Int) * (((r + 1) * (r + 1) : Nat) : Int) = (C : Int) * (((1 + r) * (1 + r) : Nat) : Int)
        have : 1 + r = r + 1 := by omega
        rw [this]
      exact QRat.eqv_trans (QRat.eqv_add_cancel hz hcongr) (QRat.zero_add_eqv _)
    exact QRat.le_trans h1 (qrat_eqv_le_of_eqv (QRat.eqv_symm hshift) (inv_sq_sum_le_two (1 + R) C))
  have htot := QRat.add_le_add h0 hsum_R
  have hsum_eq : QRat.eqv (QRat.ofNat 1 + QRat.ofNat (2 * C)) (QRat.ofNat (1 + 2 * C)) := by
    show (1 * 1 + ((2 * C : Nat) : Int) * 1) * 1 = ((1 + 2 * C : Nat) : Int) * ((1 * 1 : Nat) : Int)
    omega
  exact qrat_le_of_le_eqv htot hsum_eq

/-! ### Part 3: Sharp Criticality Witness at `Θ(N / log N)` (Unbounded Divergence) -/

/-- Explicit logarithmic-density set `A_log`: for `n ≥ 1`, let `m = Nat.log2 n`; include `n` iff
    `n - 2^m` is a multiple of `m + 1` (density `≥ 1 / (m + 1) = Θ(1 / log n)`). -/
def logDensitySet (n : Nat) : Bool :=
  if n = 0 then false
  else
    let m := Nat.log2 n
    decide ((n - 2 ^ m) % (m + 1) = 0)

theorem log_density_block_lower (m : Nat) :
    2 ^ m ≤ (m + 1) * blockCount m logDensitySet := by
  unfold blockCount
  have hlog : ∀ j, j < 2 ^ m → Nat.log2 (2 ^ m + j) = m := by
    intro j hj
    have hge : m ≤ Nat.log2 (2 ^ m + j) := by
      have h := Nat.log2_lt (n := 2 ^ m + j) (k := m) (by have := Nat.two_pow_pos m; omega)
      by_cases hlt : Nat.log2 (2 ^ m + j) < m
      · have := h.mp hlt; omega
      · omega
    have hle : Nat.log2 (2 ^ m + j) < m + 1 := by
      have h := Nat.log2_lt (n := 2 ^ m + j) (k := m + 1) (by have := Nat.two_pow_pos m; omega)
      apply h.mpr
      rw [Nat.pow_succ]; omega
    omega
  have hcongr : natSum (2 ^ m) (fun j => b2n (logDensitySet (2 ^ m + j))) =
                natSum (2 ^ m) (fun j => b2n (decide (j % (m + 1) = 0))) := by
    refine natSum_congr (fun j hj => ?_)
    unfold logDensitySet
    have hne : 2 ^ m + j ≠ 0 := by have := Nat.two_pow_pos m; omega
    rw [ite_neg hne]
    simp only [hlog j hj, Nat.add_sub_cancel_left]
  rw [hcongr]
  -- Count multiples of (m + 1) in [0, N): (m + 1) * count ≥ N for EVERY N!
  have hmult : ∀ N, N ≤ (m + 1) * natSum N (fun j => b2n (decide (j % (m + 1) = 0))) := by
    intro N
    have hq : ∀ q, q * (m + 1) ≤ (m + 1) * natSum (q * (m + 1)) (fun j => b2n (decide (j % (m + 1) = 0))) := by
      intro q
      induction q with
      | zero => simp [natSum]
      | succ t ih =>
        have hsp : (t + 1) * (m + 1) = t * (m + 1) + (m + 1) := Nat.succ_mul t (m + 1)
        rw [hsp, natSum_split]
        -- j = t * (m + 1) + 0 is a multiple of (m + 1), contributing at least 1!
        have hone : 1 ≤ natSum (m + 1) (fun i => b2n (decide ((t * (m + 1) + i) % (m + 1) = 0))) := by
          have hsp1 := natSum_split 1 m (fun i => b2n (decide ((t * (m + 1) + i) % (m + 1) = 0)))
          rw [Nat.add_comm 1 m] at hsp1
          rw [hsp1]
          have hb1 : b2n true = 1 := rfl
          simp only [natSum_succ, natSum_zero, Nat.zero_add, Nat.add_zero, Nat.mul_mod_left,
                     decide_true, hb1]
          omega
        have hmul_add : (m + 1) * (natSum (t * (m + 1)) (fun j => b2n (decide (j % (m + 1) = 0))) +
                          natSum (m + 1) (fun i => b2n (decide ((t * (m + 1) + i) % (m + 1) = 0)))) =
                        (m + 1) * natSum (t * (m + 1)) (fun j => b2n (decide (j % (m + 1) = 0))) +
                        (m + 1) * natSum (m + 1) (fun i => b2n (decide ((t * (m + 1) + i) % (m + 1) = 0))) :=
          Nat.mul_add _ _ _
        rw [hmul_add]
        have hstep1 : (m + 1) * 1 ≤ (m + 1) * natSum (m + 1) (fun i => b2n (decide ((t * (m + 1) + i) % (m + 1) = 0))) :=
          Nat.mul_le_mul_left (m + 1) hone
        omega
    -- If N = q * (m + 1) + r with 0 < r < m + 1, the very next multiple is at q*(m+1) < N!
    let q := N / (m + 1)
    let r := N % (m + 1)
    have hdiv : q * (m + 1) + r = N := by
      have := Nat.div_add_mod N (m + 1); rw [Nat.mul_comm] at this; exact this
    by_cases hr0 : r = 0
    · rw [← hdiv, hr0, Nat.add_zero]; exact hq q
    · have hN_eq : N = q * (m + 1) + 1 + (r - 1) := by omega
      have hr_lt : r < m + 1 := Nat.mod_lt N (Nat.succ_pos m)
      have hge_q1 : natSum (q * (m + 1)) (fun j => b2n (decide (j % (m + 1) = 0))) + 1 ≤
                    natSum N (fun j => b2n (decide (j % (m + 1) = 0))) := by
        have hspN := natSum_split (q * (m + 1) + 1) (r - 1) (fun j => b2n (decide (j % (m + 1) = 0)))
        rw [← hN_eq] at hspN
        rw [hspN, natSum_succ]
        have hb1 : b2n true = 1 := rfl
        simp only [Nat.mul_mod_left, decide_true, hb1]
        omega
      have h1 := hq q
      have h2 := Nat.mul_le_mul_left (m + 1) hge_q1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
  exact hmult (2 ^ m)

/-- **Sharp Criticality Divergence Theorem (`Θ(N / log N)` Diverges Unboundedly):**
    For EVERY `R`, `harmonicSum (2 ^ (2 ^ R) - 1) logDensitySet ≥ R / 4`!
    Together with `double_log_rate_summable`, this establishes the exact logarithmic separation
    between `O(N / log N)` (divergent) and `O(N / (log N · (log log N)^2))` (uniformly summable). -/
theorem log_density_diverges_unbounded (R : Nat) :
    QRat.mkPos (R : Int) 4 (by decide) ≤ harmonicSum (2 ^ (2 ^ R) - 1) logDensitySet := by
  apply qrat_le_of_le_eqv _ (QRat.eqv_symm (harmonicSum_two_pow_eqv (2 ^ R) logDensitySet))
  -- Group into super-blocks r = 0..R-1, each contributing ≥ 1/4!
  have hsuper : ∀ K,
      QRat.eqv (qratSum (2 ^ K) (fun m => dyadicBlock m logDensitySet))
               (dyadicBlock 0 logDensitySet +
                qratSum K (fun r => qratSum (2 ^ r) (fun j => dyadicBlock (2 ^ r + j) logDensitySet))) := by
    intro K
    induction K with
    | zero =>
      simp only [Nat.pow_zero, qratSum_succ, qratSum_zero]
      exact QRat.eqv_trans (QRat.zero_add_eqv _) (QRat.eqv_symm (QRat.add_zero_eqv _))
    | succ t ih =>
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
      rw [hpow, qratSum_succ]
      have hsp := qratSum_split (2 ^ t) (2 ^ t) (fun m => dyadicBlock m logDensitySet)
      exact QRat.eqv_trans hsp
        (QRat.eqv_trans (QRat.eqv_add_cancel ih (QRat.eqv_refl _)) (QRat.add_assoc_eqv _ _ _))
  apply qrat_le_of_le_eqv _ (QRat.eqv_symm (hsuper R))
  -- Each block m has dyadicBlock m ≥ blockCount m / 2^(m+1) ≥ 1 / (2 * (m + 1))!
  have hblk_lower : ∀ m,
      QRat.mkPos 1 (2 * (m + 1)) (Nat.mul_pos (by decide) (Nat.succ_pos m)) ≤
      dyadicBlock m logDensitySet := by
    intro m
    have hlow : qratSum (2 ^ m) (fun j =>
        QRat.mkPos (b2n (logDensitySet (2 ^ m + j)) : Int) (2 ^ (m + 1)) (Nat.two_pow_pos (m + 1))) ≤
        dyadicBlock m logDensitySet := by
      unfold dyadicBlock
      refine qratSum_le (fun j hj => ?_)
      show (b2n (logDensitySet (2 ^ m + j)) : Int) * ((2 ^ m + j : Nat) : Int) ≤
           (b2n (logDensitySet (2 ^ m + j)) : Int) * ((2 ^ (m + 1) : Nat) : Int)
      have hnn : (0 : Int) ≤ (b2n (logDensitySet (2 ^ m + j)) : Int) := Int.natCast_nonneg _
      have hden : ((2 ^ m + j : Nat) : Int) ≤ ((2 ^ (m + 1) : Nat) : Int) := by
        rw [Nat.pow_succ]; omega
      exact Int.mul_le_mul_of_nonneg_left hden hnn
    apply QRat.le_trans _ hlow
    apply qrat_le_of_le_eqv _ (QRat.eqv_symm (qratSum_same_den (2 ^ m) (2 ^ (m + 1)) (Nat.two_pow_pos (m + 1))
      (fun j => b2n (logDensitySet (2 ^ m + j)))))
    show (1 : Int) * ((2 ^ (m + 1) : Nat) : Int) ≤
         (blockCount m logDensitySet : Int) * ((2 * (m + 1) : Nat) : Int)
    have hlc := log_density_block_lower m
    have hmul : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hmul, Int.one_mul, Int.natCast_mul, Int.natCast_mul]
    have h1 : ((2 : Nat) : Int) * ((2 ^ m : Nat) : Int) ≤
              ((2 : Nat) : Int) * (((m + 1 : Nat) : Int) * (blockCount m logDensitySet : Int)) := by
      have : ((2 ^ m : Nat) : Int) ≤ (((m + 1) * blockCount m logDensitySet : Nat) : Int) :=
        Int.ofNat_le.mpr hlc
      rw [Int.natCast_mul] at this
      omega
    have h2 : (blockCount m logDensitySet : Int) * (((2 : Nat) : Int) * ((m + 1 : Nat) : Int)) =
              ((2 : Nat) : Int) * (((m + 1 : Nat) : Int) * (blockCount m logDensitySet : Int)) := by ac_rfl
    rw [h2]; exact h1
  -- Each super-block r has 2^r terms with m = 2^r + j < 2^(r+1), so 2*(m+1) ≤ 4 * 2^r,
  -- hence each super-block sum ≥ 2^r / (4 * 2^r) = 1/4!
  have hsuper_ge : ∀ r, r < R →
      QRat.mkPos 1 4 (by decide) ≤
      qratSum (2 ^ r) (fun j => dyadicBlock (2 ^ r + j) logDensitySet) := by
    intro r _
    have h1 : qratSum (2 ^ r) (fun _ => QRat.mkPos 1 (4 * 2 ^ r) (Nat.mul_pos (by decide) (Nat.two_pow_pos r))) ≤
              qratSum (2 ^ r) (fun j => dyadicBlock (2 ^ r + j) logDensitySet) := by
      refine qratSum_le (fun j hj => ?_)
      apply QRat.le_trans _ (hblk_lower (2 ^ r + j))
      show (1 : Int) * ((2 * (2 ^ r + j + 1) : Nat) : Int) ≤ (1 : Int) * ((4 * 2 ^ r : Nat) : Int)
      omega
    apply QRat.le_trans _ h1
    apply qrat_le_of_le_eqv _ (QRat.eqv_symm (qratSum_same_den (2 ^ r) (4 * 2 ^ r)
      (Nat.mul_pos (by decide) (Nat.two_pow_pos r)) (fun _ => 1)))
    rw [natSum_const, Nat.mul_one]
    show (1 : Int) * ((4 * 2 ^ r : Nat) : Int) ≤ ((2 ^ r : Nat) : Int) * 4
    omega
  have hsum_ge : QRat.mkPos (R : Int) 4 (by decide) ≤
      qratSum R (fun r => qratSum (2 ^ r) (fun j => dyadicBlock (2 ^ r + j) logDensitySet)) := by
    have h1 := qratSum_le hsuper_ge
    apply QRat.le_trans _ h1
    apply qrat_le_of_le_eqv _ (QRat.eqv_symm (qratSum_same_den R 4 (by decide) (fun _ => 1)))
    rw [natSum_const, Nat.mul_one]
    exact QRat.le_refl _
  have h0_nn : QRat.ofNat 0 ≤ dyadicBlock 0 logDensitySet := by
    apply QRat.le_trans _ (hblk_lower 0)
    show (0 : Int) * ((2 * (0 + 1) : Nat) : Int) ≤ (1 : Int) * 1
    omega
  have htot := QRat.add_le_add h0_nn hsum_ge
  exact qrat_eqv_le_of_eqv (QRat.eqv_symm (QRat.zero_add_eqv _)) htot

/-! ### Part 4: Direct Pillar-1 (All-k D-Flow) → Pillar-5 (Erdős Problem #3) Bridge -/

/-- A subset `A : Nat → Bool` is globally `k`-AP-free on `ℕ⁺` iff no `x ≥ 1`, `d ≥ 1` has
    `A (x + j * d) = true` for all `j < k`. -/
def IsKAPFreePos (k : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d : Nat, 1 ≤ x → 0 < d → ∃ j : Nat, j < k ∧ A (x + j * d) = false

/-- **Conditional D-Flow → Erdős #3 Bridge (`dflow_summability_implies_erdos3`):**
    Fix any `k ≥ 3`. Suppose that at every dyadic scale `m ≥ 1`, every `(k, 2^m)`-safe periodic word `W`
    satisfies `q_m * W.weight ≤ p_m * W.period` with `m * (Nat.log2 m + 1)^2 * p_m ≤ C * q_m`.
    Then EVERY globally `k`-AP-free subset `A ⊆ ℕ⁺` has uniformly bounded reciprocal sums:
    `harmonicSum (2 ^ (2 ^ R) - 1) A ≤ 1 + 2 * k * C` for ALL `R`! -/
theorem dflow_summability_implies_erdos3 {k C : Nat} (hk : 3 ≤ k)
    (p q : Nat → Nat)
    (hq_pos : ∀ m, 1 ≤ m → 0 < q m)
    (hdflow : ∀ m, 1 ≤ m → ∀ W : PeriodicWord, IsDSafePeriodic k (2 ^ m) W →
      q m * W.weight ≤ p m * W.period)
    (hdecay : ∀ m, 1 ≤ m → m * (Nat.log2 m + 1) * (Nat.log2 m + 1) * p m ≤ C * q m)
    (A : Nat → Bool) (hfree : IsKAPFreePos k A) (R : Nat) :
    harmonicSum (2 ^ (2 ^ R) - 1) A ≤ QRat.ofNat (1 + 2 * (k * C)) := by
  apply double_log_rate_summable (C := k * C)
  intro m hm
  let B : Nat → Bool := fun j => A (2 ^ m + j)
  have hB_free : IsKAPFreeOn k (2 ^ m) B := by
    intro x d hd _
    obtain ⟨j, hj, hfj⟩ := hfree (2 ^ m + x) d (by have := Nat.two_pow_pos m; omega) hd
    refine ⟨j, hj, ?_⟩
    dsimp only [B]
    rw [Nat.add_assoc] at hfj
    exact hfj
  have hN_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hlift := all_k_dflow_upper_lift (k := k) (D := 2 ^ m) (N := 2 ^ m) (by omega) hN_pos (A := B) hB_free
  have hbound := hdflow m hm (zeroPadPeriodic k (2 ^ m) (2 ^ m) hN_pos B) hlift.1
  rw [hlift.2.1, hlift.2.2] at hbound
  -- Period is 2^m + (k - 1) * 2^m = k * 2^m, and cardOn (2^m) B = blockCount m A!
  have hper : 2 ^ m + (k - 1) * 2 ^ m = k * 2 ^ m := by
    have : 1 + (k - 1) = k := by omega
    calc 2 ^ m + (k - 1) * 2 ^ m = 1 * 2 ^ m + (k - 1) * 2 ^ m := by rw [Nat.one_mul]
      _ = (1 + (k - 1)) * 2 ^ m := (Nat.add_mul 1 (k - 1) (2 ^ m)).symm
      _ = k * 2 ^ m := by rw [this]
  rw [hper] at hbound
  have hcard_eq : cardOn (2 ^ m) B = blockCount m A := rfl
  rw [hcard_eq] at hbound
  -- Multiply by M_wt = m * (Nat.log2 m + 1)^2 and cancel q m > 0!
  let M_wt := m * (Nat.log2 m + 1) * (Nat.log2 m + 1)
  have h1 : q m * (M_wt * blockCount m A) ≤ M_wt * (p m * (k * 2 ^ m)) := by
    have heq : q m * (M_wt * blockCount m A) = M_wt * (q m * blockCount m A) := by ac_rfl
    rw [heq]
    exact Nat.mul_le_mul_left M_wt hbound
  have h2 : M_wt * (p m * (k * 2 ^ m)) ≤ q m * (k * C * 2 ^ m) := by
    have hdec := hdecay m hm
    have h3 : (M_wt * p m) * (k * 2 ^ m) ≤ (C * q m) * (k * 2 ^ m) :=
      Nat.mul_le_mul_right (k * 2 ^ m) hdec
    have e1 : M_wt * (p m * (k * 2 ^ m)) = (M_wt * p m) * (k * 2 ^ m) := by ac_rfl
    have e2 : (C * q m) * (k * 2 ^ m) = q m * (k * C * 2 ^ m) := by ac_rfl
    omega
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) (hq_pos m hm)

/-- **Contrapositive Erdős #3 Criterion:**
    Under the same D-Flow decay hypothesis, ANY subset `A ⊆ ℕ⁺` whose reciprocal sum exceeds
    `1 + 2 * k * C` at some horizon `2 ^ (2 ^ R) - 1` MUST contain a nontrivial `k`-AP! -/
theorem erdos3_from_dflow_decay {k C : Nat} (hk : 3 ≤ k)
    (p q : Nat → Nat)
    (hq_pos : ∀ m, 1 ≤ m → 0 < q m)
    (hdflow : ∀ m, 1 ≤ m → ∀ W : PeriodicWord, IsDSafePeriodic k (2 ^ m) W →
      q m * W.weight ≤ p m * W.period)
    (hdecay : ∀ m, 1 ≤ m → m * (Nat.log2 m + 1) * (Nat.log2 m + 1) * p m ≤ C * q m)
    (A : Nat → Bool) (R : Nat)
    (hdiv : ¬ (harmonicSum (2 ^ (2 ^ R) - 1) A ≤ QRat.ofNat (1 + 2 * (k * C)))) :
    ¬ IsKAPFreePos k A :=
  fun hfree => hdiv (dflow_summability_implies_erdos3 hk p q hq_pos hdflow hdecay A hfree R)

end Wave9Suite.QuantitativeErdos3
