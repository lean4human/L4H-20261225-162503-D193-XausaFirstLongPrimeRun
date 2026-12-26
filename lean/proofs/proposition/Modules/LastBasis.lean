import WheelRun
import Mathlib.FieldTheory.Finite.Basic

namespace LastD193

def modExp (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, n =>
    let y := modExp m f (n/2)
    (y*y*(if n%2 = 0 then 1 else 2)) % m

theorem spec (m f n : ℕ) (hn : n < 2^f) :
    (modExp m f n : ZMod m) = (2 : ZMod m)^n := by
  induction f generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    simp [he,modExp]
  | succ f ih =>
    rw [pow_succ] at hn
    simp only [modExp, ZMod.natCast_mod, Nat.cast_mul, ih (n/2) (by omega)]
    by_cases h : n%2 = 0
    · simp only [ite_eq_left h, Nat.cast_one, mul_one, ← pow_add]
      congr 1
      omega
    · simp only [ite_eq_right h, ← pow_add, Nat.cast_ofNat, ← pow_succ]
      congr 1
      omega

theorem reject {m f : ℕ} (hf : m < 2^f)
    (h : modExp m f m % m ≠ 2 % m) : ¬ m.Prime := by
  intro hp
  let : Fact (Nat.Prime m) := ⟨hp⟩
  have hh := spec m f m hf
  rw [ZMod.pow_card] at hh
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_natCast, ZMod.val_ofNat] at hv
  exact h hv

def rowValue (t j : ℕ) := 3 * (residueStep^[j+1]) t + 1

def precision : ℕ → ℕ
  | 0 => 50
  | 1 => 98
  | 2 => 194
  | 3 => 386
  | _ => 770

def valid (row : ℕ × ℕ) : Bool :=
  let m := rowValue row.1 row.2
  decide (row.2 < 5) &&
    (decide (m = 1) || (decide (m < 2^(precision row.2)) && decide (modExp m (precision row.2) m % m ≠ 2 % m)))

theorem run_of_valid {row : ℕ × ℕ} (h : valid row = true) :
    ∃ k ≤ 4, karttunenRun (3*row.1+1) k := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hr : ¬ karttunenStep (karttunenValue (3*row.1+1) row.2) := by
    intro hStep
    have hprime : Nat.Prime (rowValue row.1 row.2) := by
      rw [rowValue, ← orbit_start]
      unfold karttunenValue
      rw [Function.iterate_succ_apply']
      exact hStep.2
    rcases h.2 with he | ⟨hf, hb⟩
    · exact Nat.not_prime_one (he ▸ hprime)
    · exact reject hf hb hprime
  obtain ⟨k, hk, hRun⟩ := run_of_failure hr
  exact ⟨k, by omega, hRun⟩

theorem run_of_list {rows : List (ℕ × ℕ)} (hv : rows.all valid = true)
    {t : ℕ} (ht : t ∈ rows.map Prod.fst) : ∃ k ≤ 4, karttunenRun (3*t+1) k := by
  obtain ⟨row, hm, rfl⟩ := List.mem_map.mp ht
  exact run_of_valid ((List.all_eq_true.mp hv) row hm)

end LastD193
