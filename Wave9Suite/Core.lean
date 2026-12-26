/-!
# Wave-9 Core Library (Zero-Mathlib Lean 4.36.0)

Self-contained definitions and lemmas for exact rational arithmetic (`QRat`),
finite summation, pigeonhole inequalities, and arithmetic-progression-free
predicates over intervals and cyclic groups.
-/

namespace Wave9Suite

/-- Exact rational numbers `num / den` with `den > 0`. -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace QRat

def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def ofInt (z : Int) : QRat := ⟨z, 1, Nat.zero_lt_one⟩
def mkPos (n : Int) (d : Nat) (hd : 0 < d) : QRat := ⟨n, d, hd⟩

def add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def eqv (a b : QRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : QRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : QRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : Add QRat := ⟨add⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩
instance : LE QRat := ⟨le⟩
instance : LT QRat := ⟨lt⟩

theorem eqv_refl (a : QRat) : eqv a a := rfl

theorem eqv_symm {a b : QRat} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : QRat} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

theorem le_refl (a : QRat) : a ≤ a := Int.le_refl _

theorem le_trans {a b c : QRat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have ha : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have hmid : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.le_of_mul_le_mul_right hmid hb

theorem add_le_add {a b c d : QRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have hcd : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hab : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have p1 : (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) ≤
            (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 hcd
  have p2 : (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) ≤
            (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 hab
  have lhs_eq :
      (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) =
      (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) +
      (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    have t1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
              a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
    have t2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
              c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
    rw [t1, t2]
  have rhs_eq :
      (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int) =
      (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) +
      (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    have t1 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
              b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
    have t2 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
              d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
    rw [t1, t2]
  rw [lhs_eq, rhs_eq]
  omega

theorem eqv_add_cancel {a b c d : QRat} (h1 : eqv a b) (h2 : eqv c d) :
    eqv (a + c) (b + d) :=
  Int.le_antisymm
    (add_le_add (Int.le_of_eq h1) (Int.le_of_eq h2))
    (add_le_add (Int.le_of_eq h1.symm) (Int.le_of_eq h2.symm))

theorem le_of_eqv {a b : QRat} (h : eqv a b) : a ≤ b := Int.le_of_eq h

theorem add_zero_eqv (a : QRat) : eqv (a + ofNat 0) a := by
  show (a.num * 1 + 0 * (a.den : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp

theorem zero_add_eqv (a : QRat) : eqv (ofNat 0 + a) a := by
  show (0 * (a.den : Int) + a.num * 1) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
  simp

theorem add_assoc_eqv (a b c : QRat) : eqv ((a + b) + c) (a + (b + c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
        (((a.den * b.den) * c.den : Nat) : Int)
  have hden : ((a.den * (b.den * c.den) : Nat) : Int) = (((a.den * b.den) * c.den : Nat) : Int) := by
    rw [Nat.mul_assoc]
  rw [hden]
  congr 1
  simp only [Int.natCast_mul, Int.add_mul]
  have t1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) := by ac_rfl
  have t2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have t3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
  rw [t1, t2, t3]
  omega

theorem sub_add_cancel_eqv (a b : QRat) : eqv ((a - b) + b) a := by
  show ((a.num * (b.den : Int) - b.num * (a.den : Int)) * (b.den : Int) +
        b.num * ((a.den * b.den : Nat) : Int)) * (a.den : Int) =
       a.num * (((a.den * b.den) * b.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.sub_mul, Int.add_mul]
  have t1 : b.num * (a.den : Int) * (b.den : Int) * (a.den : Int) =
            b.num * ((a.den : Int) * (b.den : Int)) * (a.den : Int) := by ac_rfl
  have t2 : a.num * (b.den : Int) * (b.den : Int) * (a.den : Int) =
            a.num * ((a.den : Int) * (b.den : Int) * (b.den : Int)) := by ac_rfl
  omega

theorem add_sub_eqv (a b c : QRat) : eqv ((a - b) + (b - c)) (a - c) := by
  show ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) *
        ((a.den * c.den : Nat) : Int) =
       (a.num * (c.den : Int) - c.num * (a.den : Int)) *
        (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.sub_mul, Int.add_mul]
  have t1 : a.num * (b.den : Int) * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (c.den : Int)) =
            a.num * (c.den : Int) * ((a.den : Int) * (b.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  have t2 : b.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (c.den : Int)) =
            b.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  have t3 : c.num * (b.den : Int) * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
            c.num * (a.den : Int) * ((a.den : Int) * (b.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  omega

end QRat

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `Nat`. -/
def natSum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => natSum m f + f m

theorem natSum_zero (f : Nat → Nat) : natSum 0 f = 0 := rfl

theorem natSum_succ (n : Nat) (f : Nat → Nat) :
    natSum (n + 1) f = natSum n f + f n := rfl

theorem natSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSum_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem natSum_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    natSum n f ≤ natSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [natSum_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem natSum_const (n c : Nat) : natSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [natSum]
  | succ m ih =>
    simp only [natSum_succ, ih, Nat.succ_mul]

theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSum_succ, ih]
    omega

theorem natSum_mul_left (n c : Nat) (f : Nat → Nat) :
    natSum n (fun i => c * f i) = c * natSum n f := by
  induction n with
  | zero => simp [natSum]
  | succ m ih =>
    simp only [natSum_succ, ih, Nat.mul_add]

theorem natSum_swap (m n : Nat) (f : Nat → Nat → Nat) :
    natSum m (fun i => natSum n (fun j => f i j)) =
    natSum n (fun j => natSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [natSum_zero]
    symm
    induction n with
    | zero => rfl
    | succ k ihk => simp [natSum_succ, ihk]
  | succ m ihm =>
    simp only [natSum_succ, ihm, ← natSum_add]

theorem natSum_split (a b : Nat) (f : Nat → Nat) :
    natSum (a + b) f = natSum a f + natSum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [natSum]
  | succ k ih =>
    rw [Nat.add_succ, natSum_succ, natSum_succ, ih, Nat.add_assoc]

/-- Pigeonhole on `natSum`: if `n > 0`, some `i < n` has `natSum n f ≤ n * f i`. -/
theorem natSum_exists_ge_avg {n : Nat} (hn : 0 < n) (f : Nat → Nat) :
    ∃ i, i < n ∧ natSum n f ≤ n * f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨0, Nat.zero_lt_one, ?_⟩
      simp [natSum]
    | succ k =>
      obtain ⟨i, hi, hle⟩ := ih (Nat.succ_pos k)
      by_cases hcmp : f i ≤ f (k + 1)
      · refine ⟨k + 1, Nat.lt_succ_self _, ?_⟩
        have h1 : (k + 1) * f i ≤ (k + 1) * f (k + 1) := Nat.mul_le_mul_left _ hcmp
        rw [natSum_succ]
        have h2 : (k + 1 + 1) * f (k + 1) = (k + 1) * f (k + 1) + f (k + 1) := Nat.succ_mul _ _
        omega
      · refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
        rw [natSum_succ]
        have h2 : (k + 1 + 1) * f i = (k + 1) * f i + f i := Nat.succ_mul _ _
        omega

/-- Sum of `f 0 + ... + f (n - 1)` in `Int`. -/
def intSum (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => intSum m f + f m

theorem intSum_succ (n : Nat) (f : Nat → Int) :
    intSum (n + 1) f = intSum n f + f n := rfl

theorem intSum_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    intSum n f ≤ intSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [intSum_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem intSum_const (n : Nat) (c : Int) : intSum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum_succ, ih, Int.natCast_succ]
    rw [Int.add_mul, Int.one_mul]

theorem intSum_add (n : Nat) (f g : Nat → Int) :
    intSum n (fun i => f i + g i) = intSum n f + intSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [intSum_succ, ih]
    omega

theorem intSum_telescope (n : Nat) (V : Nat → Int) :
    intSum n (fun i => V i - V (i + 1)) = V 0 - V n := by
  induction n with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum_succ, ih]
    omega

/-- Indicator of a Bool predicate as `Nat`. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Size of a Boolean subset of `{0, ..., N - 1}`. -/
def cardOn (N : Nat) (A : Nat → Bool) : Nat :=
  natSum N (fun x => b2n (A x))

/-- A subset `A : Nat → Bool` of `[0, N)` is `k`-AP-free iff no `x` and `d ≥ 1`
    have `x + j * d < N` and `A (x + j * d) = true` for all `j < k`. -/
def IsKAPFreeOn (k N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d : Nat, 0 < d → x + (k - 1) * d < N →
    ∃ j : Nat, j < k ∧ A (x + j * d) = false

/-- Upper-bound statement `r_k(N) ≤ B`: every `k`-AP-free subset of `[0, N)` has size `≤ B`. -/
def RkLe (k N B : Nat) : Prop :=
  ∀ A : Nat → Bool, IsKAPFreeOn k N A → cardOn N A ≤ B

/-- Exact extremal value `r_k(N) = R`. -/
def IsRkExact (k N R : Nat) : Prop :=
  (∃ A : Nat → Bool, IsKAPFreeOn k N A ∧ cardOn N A = R) ∧ RkLe k N R

/-- A subset `A : Nat → Bool` of `[0, N)` is `D`-safe for `k`-APs iff it contains
    no nontrivial `k`-AP with step `1 ≤ d ≤ D`. -/
def IsDSafeOn (k D N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d : Nat, 0 < d → d ≤ D → x + (k - 1) * d < N →
    ∃ j : Nat, j < k ∧ A (x + j * d) = false

theorem isKAPFreeOn_of_dSafeOn {k D N : Nat} {A : Nat → Bool}
    (hk : 2 ≤ k) (hD : N - 1 ≤ (k - 1) * D) (hsafe : IsDSafeOn k D N A) :
    IsKAPFreeOn k N A := by
  intro x d hd hlt
  have hdle : d ≤ D := by
    have h1 : (k - 1) * d ≤ N - 1 := by omega
    have h2 : (k - 1) * d ≤ (k - 1) * D := Nat.le_trans h1 hD
    have hk1 : 0 < k - 1 := by omega
    exact Nat.le_of_mul_le_mul_left h2 hk1
  exact hsafe x d hd hdle hlt

theorem cardOn_le_N (N : Nat) (A : Nat → Bool) : cardOn N A ≤ N := by
  have h : natSum N (fun x => b2n (A x)) ≤ natSum N (fun _ => 1) :=
    natSum_le (fun i _ => by unfold b2n; cases A i <;> decide)
  rw [natSum_const, Nat.mul_one] at h
  exact h

/-- Non-deprecated Lean 4.36.0 conditional rewrite helpers (`if c then a else b`). -/
theorem ite_pos.{u} {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

theorem ite_neg.{u} {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

end Wave9Suite
