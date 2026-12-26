import WheelRun
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.IntervalCases

def repeatMask (mask p : ℕ) : ℕ → ℕ
  | 0 => mask
  | k+1 =>
    let b := repeatMask mask p k
    b ||| (b <<< (p * 2^k))

theorem periodic_bit {mask p : ℕ} (hm : mask < 2^p) :
    ∀ k i : ℕ, (repeatMask mask p k).testBit i =
      (decide (i < p * 2^k) && mask.testBit (i % p)) := by
  intro k
  induction k with
  | zero =>
    intro i
    simp only [repeatMask, pow_zero, Nat.mul_one]
    by_cases h : i < p
    · simp [h, Nat.mod_eq_of_lt h]
    · have hpow : 2^p ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      have hf : mask.testBit i = false := Nat.testBit_lt_two_pow (hm.trans_le hpow)
      simp [h, hf]
  | succ k ih =>
    intro i
    simp only [repeatMask, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    have hwidth : p * 2^(k+1) = p * 2^k + p * 2^k := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [hwidth]
    by_cases h : i < p * 2^k
    · have hi : i < p * 2^k + p * 2^k := by omega
      simp [h, hi, show ¬ i ≥ p * 2^k by omega]
    · have he : (i-p*2^k) % p = i % p := by
        have eq : i-p*2^k + p*2^k = i := by omega
        calc
          (i-p*2^k) % p = ((i-p*2^k)+p*2^k) % p := by
            simp [Nat.add_mod]
          _ = i % p := by rw [eq]
      rw [he]
      by_cases hi : i < p * 2^k + p * 2^k
      · simp [h, hi, show i ≥ p * 2^k by omega, show i-p*2^k < p*2^k by omega]
      · simp [h, hi, show i ≥ p * 2^k by omega, show ¬ i-p*2^k < p*2^k by omega]

def mask7 : ℕ := 42

theorem mask7_correct (i : ℕ) (hi : i < 7) :
    mask7.testBit i = true ↔ i = 1 ∨ i = 3 ∨ i = 5 := by
  interval_cases i <;> decide +kernel

def mask13 : ℕ := 432

theorem mask13_correct (i : ℕ) (hi : i < 13) :
    mask13.testBit i = true ↔ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 := by
  interval_cases i <;> decide +kernel

def mask19 : ℕ := 250462

theorem mask19_correct (i : ℕ) (hi : i < 19) :
    mask19.testBit i = true ↔ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 9 ∨ i = 12 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by
  interval_cases i <;> decide +kernel

def mask31 : ℕ := 828984134

theorem mask31_correct (i : ℕ) (hi : i < 31) :
    mask31.testBit i = true ↔ i = 1 ∨ i = 2 ∨ i = 6 ∨ i = 8 ∨ i = 9 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 19 ∨ i = 21 ∨ i = 22 ∨ i = 24 ∨ i = 28 ∨ i = 29 := by
  interval_cases i <;> decide +kernel

def baseWheel : ℕ :=
  repeatMask mask7 7 13 |||
  repeatMask mask13 13 13 |||
  repeatMask mask19 19 12 |||
  repeatMask mask31 31 11

theorem baseWheel_correct (i : ℕ) (hi : i < 53599) :
    baseWheel.testBit i = true ↔ wheelHit i := by
  unfold baseWheel
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  rw [periodic_bit (p := 7) (mask := mask7) (by decide) 13 i]
  rw [periodic_bit (p := 13) (mask := mask13) (by decide) 13 i]
  rw [periodic_bit (p := 19) (mask := mask19) (by decide) 12 i]
  rw [periodic_bit (p := 31) (mask := mask31) (by decide) 11 i]
  simp only [Bool.or_eq_true]
  have hb7 : decide (i < 7 * 2^13) = true := decide_eq_true_eq.mpr (by omega)
  rw [hb7, Bool.true_and, mask7_correct _ (Nat.mod_lt _ (by decide))]
  have hb13 : decide (i < 13 * 2^13) = true := decide_eq_true_eq.mpr (by omega)
  rw [hb13, Bool.true_and, mask13_correct _ (Nat.mod_lt _ (by decide))]
  have hb19 : decide (i < 19 * 2^12) = true := decide_eq_true_eq.mpr (by omega)
  rw [hb19, Bool.true_and, mask19_correct _ (Nat.mod_lt _ (by decide))]
  have hb31 : decide (i < 31 * 2^11) = true := decide_eq_true_eq.mpr (by omega)
  rw [hb31, Bool.true_and, mask31_correct _ (Nat.mod_lt _ (by decide))]
  unfold wheelHit
  simp only [or_assoc]
