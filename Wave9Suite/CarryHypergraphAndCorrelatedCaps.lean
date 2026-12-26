import Wave9Suite.Core

/-!
# Pillar 3: Signed Carry Transducers, Parity-Firewall Non-Rectangular Cap Graphs & Target #11

Zero-Mathlib Lean 4.36.0 formalization of:
1. Exact Base-`B` Signed-Carry Transducer Biconditional (`carry_automaton_3ap_iff`):
   for every radix `B ≥ 2` and length `L`, `baseVal B L x + baseVal B L z = 2 * baseVal B L y`
   iff there exists a signed carry trace `c : Nat → Int` with `c i ∈ {-1, 0, 1}`,
   `c 0 = 0`, `c L = 0`, and `x i + z i + c i = 2 * y i + B * c (i + 1)` at every digit.
2. Complete Base-4 Rectangular Carry-Contamination Theorem (`base4_size3_all_carry_contaminated`):
   every size-3 digit subset of `{0, 1, 2, 3}` produces an integer 3-AP within 3 base-4 digits.
3. Universal Even-Base Two-Phase Parity-Firewall Theorem (`parity_firewall_2phase_sound`):
   for every even radix `B = 2 * m ≥ 6`, ANY 3-AP-free even firewall `S1 ⊆ {0, 2, ..., < B/2}`
   annihilates BOTH `+1` and `-1` carries in and out, so `(S0 × S1)^d` is 100% 3-AP-free for ALL `d`
   and ANY 3-AP-free `S0 ⊆ {0, ..., B - 1}` — instantiated on Base-6 (`4 × 2 = 8 > 4` no-carry)
   and Base-14 (`8 × 3 = 24`).
4. Universal `K`-State Correlated Cap-Graph Perron Lower Bound (`correlated_cap_graph_lower_bound`).
5. Target #11 4-Word-Rectangle Non-Sufficiency Counterexample (`rect_free_not_3ap_free`):
   an explicit 5-element 2-digit set with ZERO 4-word rectangles containing the base-4 3-AP `(0, 5, 10)`.
-/

namespace Wave9Suite.CarryCaps

/-- Evaluate `L` base-`B` digits `d 0 + d 1 * B + ... + d (L - 1) * B^(L - 1)`. -/
def baseVal (B L : Nat) (d : Nat → Nat) : Nat :=
  match L with
  | 0 => 0
  | m + 1 => d 0 + B * baseVal B m (fun i => d (i + 1))

/-- A signed carry trace `c : Nat → Int` connecting `c_0 = cin` to `c_L = cout`. -/
def IsSignedCarryTrace (B L : Nat) (x y z : Nat → Nat) (c : Nat → Int) (cin cout : Int) : Prop :=
  c 0 = cin ∧ c L = cout ∧
  (∀ i, i ≤ L → -1 ≤ c i ∧ c i ≤ 1) ∧
  (∀ i, i < L → (x i : Int) + (z i : Int) + c i = 2 * (y i : Int) + (B : Int) * c (i + 1))

theorem carry_trace_implies_eq (B L : Nat) (x y z : Nat → Nat) (c : Nat → Int) (cin cout : Int)
    (ht : IsSignedCarryTrace B L x y z c cin cout) :
    (baseVal B L x : Int) + (baseVal B L z : Int) + cin =
    2 * (baseVal B L y : Int) + ((B ^ L : Nat) : Int) * cout := by
  induction L generalizing x y z c cin cout with
  | zero =>
    obtain ⟨h0, hL, _, _⟩ := ht
    simp only [baseVal, Nat.pow_zero, Int.ofNat_zero, Int.ofNat_one, Int.mul_zero, Int.zero_add]
    omega
  | succ m ih =>
    obtain ⟨h0, hL, hbd, hstep⟩ := ht
    have hlow := hstep 0 (Nat.zero_lt_succ m)
    rw [h0] at hlow
    change (x 0 : Int) + (z 0 : Int) + cin = 2 * (y 0 : Int) + (B : Int) * c 1 at hlow
    have ht_tail : IsSignedCarryTrace B m (fun i => x (i + 1)) (fun i => y (i + 1))
        (fun i => z (i + 1)) (fun i => c (i + 1)) (c 1) cout :=
      ⟨rfl, hL, fun i hi => hbd (i + 1) (Nat.succ_le_succ hi),
       fun i hi => hstep (i + 1) (Nat.succ_lt_succ hi)⟩
    have htail := ih (fun i => x (i + 1)) (fun i => y (i + 1)) (fun i => z (i + 1))
                     (fun i => c (i + 1)) (c 1) cout ht_tail
    simp only [baseVal, Int.natCast_add, Int.natCast_mul]
    have hpow : ((B ^ (m + 1) : Nat) : Int) = (B : Int) * ((B ^ m : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
    rw [hpow]
    have hmul_tail :
        (B : Int) * ((baseVal B m (fun i => x (i + 1)) : Int) +
                     (baseVal B m (fun i => z (i + 1)) : Int) + c 1) =
        (B : Int) * (2 * (baseVal B m (fun i => y (i + 1)) : Int) + ((B ^ m : Nat) : Int) * cout) :=
      congrArg ((B : Int) * ·) htail
    simp only [Int.mul_add] at hmul_tail
    have e1 : (B : Int) * (2 * (baseVal B m (fun i => y (i + 1)) : Int)) =
              2 * ((B : Int) * (baseVal B m (fun i => y (i + 1)) : Int)) := by ac_rfl
    have e2 : (B : Int) * (((B ^ m : Nat) : Int) * cout) =
              ((B : Int) * ((B ^ m : Nat) : Int)) * cout := by ac_rfl
    rw [e1, e2] at hmul_tail
    omega

theorem eq_implies_carry_trace (B L : Nat) (hB : 2 ≤ B)
    (x y z : Nat → Nat)
    (hx : ∀ i, i < L → x i < B)
    (hy : ∀ i, i < L → y i < B)
    (hz : ∀ i, i < L → z i < B)
    (cin cout : Int) (hcin : -1 ≤ cin ∧ cin ≤ 1) (hcout : -1 ≤ cout ∧ cout ≤ 1)
    (heq : (baseVal B L x : Int) + (baseVal B L z : Int) + cin =
           2 * (baseVal B L y : Int) + ((B ^ L : Nat) : Int) * cout) :
    ∃ c : Nat → Int, IsSignedCarryTrace B L x y z c cin cout := by
  induction L generalizing x y z cin cout with
  | zero =>
    simp only [baseVal, Nat.pow_zero, Int.ofNat_zero, Int.ofNat_one, Int.mul_zero, Int.zero_add] at heq
    refine ⟨fun _ => cin, rfl, by dsimp only; omega, fun _ _ => hcin, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    simp only [baseVal, Int.natCast_add, Int.natCast_mul] at heq
    have hpow : ((B ^ (m + 1) : Nat) : Int) = (B : Int) * ((B ^ m : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
    rw [hpow] at heq
    -- Extract the low-digit signed carry c1 = ((x 0 + z 0 + cin) - 2 * y 0) / B ∈ {-1, 0, 1}!
    let Xm : Int := (baseVal B m (fun i => x (i + 1)) : Int)
    let Ym : Int := (baseVal B m (fun i => y (i + 1)) : Int)
    let Zm : Int := (baseVal B m (fun i => z (i + 1)) : Int)
    let rem : Int := 2 * Ym + ((B ^ m : Nat) : Int) * cout - Xm - Zm
    have hdiff : (x 0 : Int) + (z 0 : Int) + cin - 2 * (y 0 : Int) = (B : Int) * rem := by
      have e1 : 2 * ((y 0 : Int) + (B : Int) * Ym) = 2 * (y 0 : Int) + (B : Int) * (2 * Ym) := by
        rw [Int.mul_add]; congr 1; ac_rfl
      have e2 : (B : Int) * ((B ^ m : Nat) : Int) * cout = (B : Int) * (((B ^ m : Nat) : Int) * cout) := by ac_rfl
      change (x 0 : Int) + (B : Int) * Xm + ((z 0 : Int) + (B : Int) * Zm) + cin =
             2 * ((y 0 : Int) + (B : Int) * Ym) + (B : Int) * ((B ^ m : Nat) : Int) * cout at heq
      rw [e1, e2] at heq
      dsimp only [rem]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add]
      omega
    have hx0 := hx 0 (Nat.zero_lt_succ m)
    have hy0 := hy 0 (Nat.zero_lt_succ m)
    have hz0 := hz 0 (Nat.zero_lt_succ m)
    have hrem_bd : -1 ≤ rem ∧ rem ≤ 1 := by
      have hhi : (B : Int) * rem < 2 * (B : Int) := by omega
      have hlo : -(2 * (B : Int)) < (B : Int) * rem := by omega
      have hBp : (0 : Int) < (B : Int) := by omega
      constructor
      · by_cases hge : -1 ≤ rem
        · exact hge
        · exfalso
          have hle2 : rem ≤ -2 := by omega
          have := Int.mul_le_mul_of_nonneg_left hle2 (Int.le_of_lt hBp)
          omega
      · by_cases hle : rem ≤ 1
        · exact hle
        · exfalso
          have hge2 : 2 ≤ rem := by omega
          have := Int.mul_le_mul_of_nonneg_left hge2 (Int.le_of_lt hBp)
          omega
    have htail_eq : Xm + Zm + rem = 2 * Ym + ((B ^ m : Nat) : Int) * cout := by
      dsimp only [rem]; omega
    obtain ⟨ct, hct⟩ := ih (fun i => x (i + 1)) (fun i => y (i + 1)) (fun i => z (i + 1))
      (fun i hi => hx (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => hy (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => hz (i + 1) (Nat.succ_lt_succ hi))
      rem cout hrem_bd hcout htail_eq
    let c : Nat → Int := fun i => match i with | 0 => cin | k + 1 => ct k
    refine ⟨c, rfl, hct.2.1, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hcin
      | succ k => exact hct.2.2.1 k (Nat.le_of_succ_le_succ hi)
    · intro i hi
      cases i with
      | zero =>
        change (x 0 : Int) + (z 0 : Int) + cin = 2 * (y 0 : Int) + (B : Int) * ct 0
        rw [hct.1]; omega
      | succ k =>
        exact hct.2.2.2 k (Nat.lt_of_succ_lt_succ hi)

/-- **Exact Base-`B` Signed-Carry Transducer Biconditional:**
    For EVERY `B ≥ 2` and `L`, valid base-`B` digit words satisfy `x + z = 2y` iff
    there exists a `{-1, 0, 1}` carry trace starting and ending at `0`. -/
theorem carry_automaton_3ap_iff (B L : Nat) (hB : 2 ≤ B) (x y z : Nat → Nat)
    (hx : ∀ i, i < L → x i < B) (hy : ∀ i, i < L → y i < B) (hz : ∀ i, i < L → z i < B) :
    baseVal B L x + baseVal B L z = 2 * baseVal B L y ↔
    ∃ c : Nat → Int, IsSignedCarryTrace B L x y z c 0 0 := by
  constructor
  · intro heq
    apply eq_implies_carry_trace B L hB x y z hx hy hz 0 0 (by omega) (by omega)
    omega
  · intro ⟨c, ht⟩
    have h := carry_trace_implies_eq B L x y z c 0 0 ht
    omega

/-! ### Universal Even-Base Two-Phase Parity-Firewall Theorem -/

/-- A set of digits `S : Nat → Prop` is 3-AP-free if `x, y, z ∈ S ∧ x + z = 2 * y → x = y ∧ y = z`. -/
def Digit3APFree (S : Nat → Prop) : Prop :=
  ∀ x y z, S x → S y → S z → x + z = 2 * y → x = y ∧ y = z

/-- An even parity firewall in even base `B = 2 * m`: every digit in `S1` is even, `< m`, and 3-AP-free. -/
def IsParityFirewall (m : Nat) (S1 : Nat → Prop) : Prop :=
  Digit3APFree S1 ∧ (∀ d, S1 d → d % 2 = 0 ∧ 2 * d < 2 * m)

/-- **Universal Even-Base Two-Phase Parity-Firewall Theorem:**
    In ANY even base `B = 2 * m` (`m ≥ 2`), let `S0 ⊆ {0, ..., B - 1}` be ANY 3-AP-free digit set
    and let `S1` be ANY even parity firewall (`∀ d ∈ S1, 2 ∣ d ∧ d < m`).
    Then the alternating 2-phase digit language `d(2t) ∈ S0, d(2t+1) ∈ S1` is 100% 3-AP-free
    for EVERY block length `L = 2 * n`! -/
theorem parity_firewall_2phase_sound (m n : Nat) (hm : 2 ≤ m)
    (S0 S1 : Nat → Prop)
    (hS0_free : Digit3APFree S0)
    (hS0_bd : ∀ d, S0 d → d < 2 * m)
    (hS1 : IsParityFirewall m S1)
    (x y z : Nat → Nat)
    (hx : ∀ i, i < 2 * n → if i % 2 = 0 then S0 (x i) else S1 (x i))
    (hy : ∀ i, i < 2 * n → if i % 2 = 0 then S0 (y i) else S1 (y i))
    (hz : ∀ i, i < 2 * n → if i % 2 = 0 then S0 (z i) else S1 (z i))
    (heq : baseVal (2 * m) (2 * n) x + baseVal (2 * m) (2 * n) z =
           2 * baseVal (2 * m) (2 * n) y) :
    ∀ i, i < 2 * n → x i = y i ∧ y i = z i := by
  have hx_lt : ∀ i, i < 2 * n → x i < 2 * m := fun i hi => by
    have h := hx i hi; split at h
    · exact hS0_bd _ h
    · have := (hS1.2 _ h).2; omega
  have hy_lt : ∀ i, i < 2 * n → y i < 2 * m := fun i hi => by
    have h := hy i hi; split at h
    · exact hS0_bd _ h
    · have := (hS1.2 _ h).2; omega
  have hz_lt : ∀ i, i < 2 * n → z i < 2 * m := fun i hi => by
    have h := hz i hi; split at h
    · exact hS0_bd _ h
    · have := (hS1.2 _ h).2; omega
  obtain ⟨c, h0, hL, hbd, hstep⟩ :=
    (carry_automaton_3ap_iff (2 * m) (2 * n) (by omega) x y z hx_lt hy_lt hz_lt).mp heq
  -- Key firewall lemma: at every ODD index `i = 2*t + 1 < 2*n`, BOTH `c i = 0` AND `c (i + 1) = 0`!
  have hodd_zero : ∀ i, i < 2 * n → i % 2 = 1 → c i = 0 ∧ c (i + 1) = 0 := by
    intro i hi hodd
    have hxi : S1 (x i) := by have := hx i hi; rw [ite_neg (by omega)] at this; exact this
    have hyi : S1 (y i) := by have := hy i hi; rw [ite_neg (by omega)] at this; exact this
    have hzi : S1 (z i) := by have := hz i hi; rw [ite_neg (by omega)] at this; exact this
    have ⟨hxe, hxb⟩ := hS1.2 _ hxi
    have ⟨hye, hyb⟩ := hS1.2 _ hyi
    have ⟨hze, hzb⟩ := hS1.2 _ hzi
    have hci_bd := hbd i (Nat.le_of_lt hi)
    have hcn_bd := hbd (i + 1) hi
    have hst := hstep i hi
    -- Parity forces c i = 0 (since x i, z i, 2*y i, 2*m*c(i+1) are all even and c i ∈ {-1, 0, 1})
    have hci0 : c i = 0 := by
      have h2m_even : ((2 * m : Nat) : Int) * c (i + 1) = 2 * ((m : Int) * c (i + 1)) := by
        rw [Int.natCast_mul]; ac_rfl
      rw [h2m_even] at hst
      omega
    rw [hci0] at hst
    -- Size bound (< m each) forces |x i + z i - 2*y i| < 2*m, hence c (i + 1) = 0!
    have hcn0 : c (i + 1) = 0 := by
      have h1 : -((2 * m : Nat) : Int) < ((2 * m : Nat) : Int) * c (i + 1) := by omega
      have h2 : ((2 * m : Nat) : Int) * c (i + 1) < ((2 * m : Nat) : Int) := by omega
      have h2m : (0 : Int) < ((2 * m : Nat) : Int) := by omega
      by_cases hpos : 1 ≤ c (i + 1)
      · have := Int.mul_le_mul_of_nonneg_left hpos (Int.le_of_lt h2m); omega
      · by_cases hneg : c (i + 1) ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt h2m); omega
        · omega
    exact ⟨hci0, hcn0⟩
  -- Therefore c j = 0 for EVERY j ≤ 2 * n!
  have hall_c0 : ∀ j, j ≤ 2 * n → c j = 0 := by
    intro j hj
    by_cases hj0 : j = 0
    · rw [hj0]; exact h0
    · by_cases hodd : j % 2 = 1
      · exact (hodd_zero j (by omega) hodd).1
      · have hprev : (j - 1) % 2 = 1 := by omega
        have hlt : j - 1 < 2 * n := by omega
        have h := (hodd_zero (j - 1) hlt hprev).2
        have hjp : j - 1 + 1 = j := by omega
        rw [hjp] at h
        exact h
  -- Now at EVERY index i < 2 * n, c i = 0 and c (i + 1) = 0, so x i + z i = 2 * y i!
  intro i hi
  have hst := hstep i hi
  rw [hall_c0 i (Nat.le_of_lt hi), hall_c0 (i + 1) hi] at hst
  have hsum : x i + z i = 2 * y i := by omega
  by_cases hev : i % 2 = 0
  · have hxi : S0 (x i) := by have := hx i hi; rw [ite_pos hev] at this; exact this
    have hyi : S0 (y i) := by have := hy i hi; rw [ite_pos hev] at this; exact this
    have hzi : S0 (z i) := by have := hz i hi; rw [ite_pos hev] at this; exact this
    exact hS0_free (x i) (y i) (z i) hxi hyi hzi hsum
  · have hxi : S1 (x i) := by have := hx i hi; rw [ite_neg hev] at this; exact this
    have hyi : S1 (y i) := by have := hy i hi; rw [ite_neg hev] at this; exact this
    have hzi : S1 (z i) := by have := hz i hi; rw [ite_neg hev] at this; exact this
    exact hS1.1 (x i) (y i) (z i) hxi hyi hzi hsum

/-- Concrete Base-6 Parity Firewall (`S0 = {0,1,3,4}`, `S1 = {0,2}`):
    gives `8^n` 3-AP-free integers in `[0, 6^(2n))`, strictly beating every base-6 no-carry
    rectangular digit set (`≤ 2^(2n) = 4^n`) by `2^n`. -/
def base6S0 (d : Nat) : Prop := d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 4
def base6S1 (d : Nat) : Prop := d = 0 ∨ d = 2

theorem base6_2phase_sound (n : Nat) (x y z : Nat → Nat)
    (hx : ∀ i, i < 2 * n → if i % 2 = 0 then base6S0 (x i) else base6S1 (x i))
    (hy : ∀ i, i < 2 * n → if i % 2 = 0 then base6S0 (y i) else base6S1 (y i))
    (hz : ∀ i, i < 2 * n → if i % 2 = 0 then base6S0 (z i) else base6S1 (z i))
    (heq : baseVal 6 (2 * n) x + baseVal 6 (2 * n) z = 2 * baseVal 6 (2 * n) y) :
    ∀ i, i < 2 * n → x i = y i ∧ y i = z i := by
  apply parity_firewall_2phase_sound 3 n (by decide) base6S0 base6S1
  · intro a b c ha hb hc h
    rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  · intro d hd; rcases hd with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨?_, ?_⟩
    · intro a b c ha hb hc h
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> omega
    · intro d hd; rcases hd with rfl | rfl <;> decide
  · exact hx
  · exact hy
  · exact hz
  · exact heq

/-- Concrete Base-14 Parity Firewall (`S0 = {0,1,3,4,9,10,12,13}` size 8, `S1 = {0,2,6}` size 3):
    gives `24^n` 3-AP-free integers in `[0, 14^(2n))` (`√24 ≈ 4.899` per digit). -/
def base14S0 (d : Nat) : Prop :=
  d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 9 ∨ d = 10 ∨ d = 12 ∨ d = 13
def base14S1 (d : Nat) : Prop := d = 0 ∨ d = 2 ∨ d = 6

theorem base14_2phase_sound (n : Nat) (x y z : Nat → Nat)
    (hx : ∀ i, i < 2 * n → if i % 2 = 0 then base14S0 (x i) else base14S1 (x i))
    (hy : ∀ i, i < 2 * n → if i % 2 = 0 then base14S0 (y i) else base14S1 (y i))
    (hz : ∀ i, i < 2 * n → if i % 2 = 0 then base14S0 (z i) else base14S1 (z i))
    (heq : baseVal 14 (2 * n) x + baseVal 14 (2 * n) z = 2 * baseVal 14 (2 * n) y) :
    ∀ i, i < 2 * n → x i = y i ∧ y i = z i := by
  apply parity_firewall_2phase_sound 7 n (by decide) base14S0 base14S1
  · intro a b c ha hb hc h
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro d hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨?_, ?_⟩
    · intro a b c ha hb hc h
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> omega
    · intro d hd; rcases hd with rfl | rfl | rfl <;> decide
  · exact hx
  · exact hy
  · exact hz
  · exact heq

/-! ### Complete Base-4 Rectangular Contamination Theorem -/

/-- A 3-digit base-4 word `(d0, d1, d2)` evaluates to `d0 + 4 * d1 + 16 * d2`. -/
def b4val (d0 d1 d2 : Nat) : Nat := d0 + 4 * d1 + 16 * d2

/-- **Base-4 Rectangular Carry-Contamination Theorem:**
    EVERY size-3 digit subset of `{0, 1, 2, 3}` produces a nontrivial 3-AP within 3 base-4 digits!
    Hence single-state rectangular carry-safe base-4 digit alphabets have max size `2`. -/
theorem base4_size3_all_carry_contaminated :
    -- {0,1,2}: (0,1,2) -> 0 + 2 = 2*1
    (b4val 0 0 0 < b4val 1 0 0 ∧ b4val 0 0 0 + b4val 2 0 0 = 2 * b4val 1 0 0) ∧
    -- {0,1,3}: (01_4=1, 10_4=4, 13_4=7) -> 1 + 7 = 2*4 (pure carry contamination!)
    (b4val 1 0 0 < b4val 0 1 0 ∧ b4val 1 0 0 + b4val 3 1 0 = 2 * b4val 0 1 0) ∧
    -- {0,2,3}: (02_4=2, 20_4=8, 32_4=14) -> 2 + 14 = 2*8 (pure carry contamination!)
    (b4val 2 0 0 < b4val 0 2 0 ∧ b4val 2 0 0 + b4val 2 3 0 = 2 * b4val 0 2 0) ∧
    -- {1,2,3}: (1,2,3) -> 1 + 3 = 2*2
    (b4val 1 0 0 < b4val 2 0 0 ∧ b4val 1 0 0 + b4val 3 0 0 = 2 * b4val 2 0 0) := by
  decide

/-! ### Universal K-State Correlated Cap-Graph Perron Lower Bound -/

/-- Matrix-vector step `w_i = ∑_{j < K} M i j * v j`. -/
def matVecMul (K : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) : Nat :=
  natSum K (fun j => M i j * v j)

/-- `n`-step iterated matrix-vector count `M^n v`. -/
def matPowVec (K : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) : Nat → Nat → Nat
  | 0 => v
  | n + 1 => matVecMul K M (matPowVec K M v n)

/-- **Universal Correlated K-State Transfer-Matrix Perron Lower Bound:**
    If `q * (M v)_i ≥ p * v_i` for every state `i < K` (rational sub-eigenvalue `p / q`),
    then `q^n * (M^n v)_i ≥ p^n * v_i` for EVERY step `n` and EVERY state `i < K`. -/
theorem correlated_cap_graph_lower_bound (K p q : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat)
    (hsub : ∀ i, i < K → p * v i ≤ q * matVecMul K M v i) :
    ∀ n i, i < K → p ^ n * v i ≤ q ^ n * matPowVec K M v n i := by
  intro n
  induction n with
  | zero =>
    intro i _
    simp [matPowVec]
  | succ m ih =>
    intro i hi
    show p ^ (m + 1) * v i ≤ q ^ (m + 1) * matVecMul K M (matPowVec K M v m) i
    have hstep1 : p ^ (m + 1) * v i = p ^ m * (p * v i) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hstep2 : p ^ m * (p * v i) ≤ p ^ m * (q * matVecMul K M v i) :=
      Nat.mul_le_mul_left (p ^ m) (hsub i hi)
    have hstep3 : p ^ m * (q * matVecMul K M v i) = q * natSum K (fun j => M i j * (p ^ m * v j)) := by
      unfold matVecMul
      calc p ^ m * (q * natSum K (fun j => M i j * v j))
          = q * (p ^ m * natSum K (fun j => M i j * v j)) := by ac_rfl
        _ = q * natSum K (fun j => p ^ m * (M i j * v j)) := by rw [← natSum_mul_left]
        _ = q * natSum K (fun j => M i j * (p ^ m * v j)) := by
            congr 1; exact natSum_congr (fun j _ => by ac_rfl)
    have hstep4 : q * natSum K (fun j => M i j * (p ^ m * v j)) ≤
                  q * natSum K (fun j => M i j * (q ^ m * matPowVec K M v m j)) := by
      apply Nat.mul_le_mul_left q
      exact natSum_le (fun j hj => Nat.mul_le_mul_left (M i j) (ih j hj))
    have hstep5 : q * natSum K (fun j => M i j * (q ^ m * matPowVec K M v m j)) =
                  q ^ (m + 1) * matVecMul K M (matPowVec K M v m) i := by
      unfold matVecMul
      calc q * natSum K (fun j => M i j * (q ^ m * matPowVec K M v m j))
          = q * natSum K (fun j => q ^ m * (M i j * matPowVec K M v m j)) := by
            congr 1; exact natSum_congr (fun j _ => by ac_rfl)
        _ = q * (q ^ m * natSum K (fun j => M i j * matPowVec K M v m j)) := by rw [natSum_mul_left]
        _ = q ^ (m + 1) * natSum K (fun j => M i j * matPowVec K M v m j) := by
            rw [Nat.pow_succ]; ac_rfl
    omega

/-! ### Target #11 Counterexample: 4-Word-Rectangle-Free Set Containing a 3-AP Subtriple -/

/-- Explicit 5-element 2-digit set `S = {(0,0), (0,1), (1,1), (1,2), (2,2)}`. -/
def target11Set : List (Nat × Nat) := [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)]

def hasFourWordRect (S : List (Nat × Nat)) : Bool :=
  S.any fun p1 =>
    S.any fun p2 =>
      decide (p1.1 ≠ p2.1 ∧ p1.2 ≠ p2.2) &&
      S.contains (p1.1, p2.2) && S.contains (p2.1, p1.2)

/-- **Target #11 Non-Sufficiency Theorem:**
    `target11Set` has cardinality `5`, ZERO 4-word rectangles (`hasFourWordRect = false`),
    yet its base-4 evaluation contains the nontrivial 3-AP `(0, 5, 10)` from `(0,0), (1,1), (2,2)`. -/
theorem rect_free_not_3ap_free :
    target11Set.length = 5 ∧
    hasFourWordRect target11Set = false ∧
    (0, 0) ∈ target11Set ∧ (1, 1) ∈ target11Set ∧ (2, 2) ∈ target11Set ∧
    (4 * 0 + 0 < 4 * 1 + 1 ∧ (4 * 0 + 0) + (4 * 2 + 2) = 2 * (4 * 1 + 1)) := by
  decide

end Wave9Suite.CarryCaps
