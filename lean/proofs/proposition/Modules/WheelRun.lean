import FirstWheel
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

def wheelHit (t : ℕ) : Prop :=
  t % 7 = 1 ∨
  t % 7 = 3 ∨
  t % 7 = 5 ∨
  t % 13 = 4 ∨
  t % 13 = 5 ∨
  t % 13 = 7 ∨
  t % 13 = 8 ∨
  t % 19 = 1 ∨
  t % 19 = 2 ∨
  t % 19 = 3 ∨
  t % 19 = 4 ∨
  t % 19 = 6 ∨
  t % 19 = 9 ∨
  t % 19 = 12 ∨
  t % 19 = 14 ∨
  t % 19 = 15 ∨
  t % 19 = 16 ∨
  t % 19 = 17 ∨
  t % 31 = 1 ∨
  t % 31 = 2 ∨
  t % 31 = 6 ∨
  t % 31 = 8 ∨
  t % 31 = 9 ∨
  t % 31 = 11 ∨
  t % 31 = 14 ∨
  t % 31 = 16 ∨
  t % 31 = 19 ∨
  t % 31 = 21 ∨
  t % 31 = 22 ∨
  t % 31 = 24 ∨
  t % 31 = 28 ∨
  t % 31 = 29

theorem wheel_failure (t : ℕ) (ht : 4 ≤ t) (hit : wheelHit t) :
    ∃ j < 5, ¬ karttunenStep (karttunenValue (3*t+1) j) := by
  unfold wheelHit at hit
  rcases hit with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, by decide, reject_7_1 t ht h⟩
  · exact ⟨1, by decide, reject_7_3 t ht h⟩
  · exact ⟨0, by decide, reject_7_5 t ht h⟩
  · exact ⟨1, by decide, reject_13_4 t ht h⟩
  · exact ⟨0, by decide, reject_13_5 t ht h⟩
  · exact ⟨0, by decide, reject_13_7 t ht h⟩
  · exact ⟨1, by decide, reject_13_8 t ht h⟩
  · exact ⟨1, by decide, reject_19_1 t ht h⟩
  · exact ⟨0, by decide, reject_19_2 t ht h⟩
  · exact ⟨4, by decide, reject_19_3 t ht h⟩
  · exact ⟨2, by decide, reject_19_4 t ht h⟩
  · exact ⟨3, by decide, reject_19_6 t ht h⟩
  · exact ⟨3, by decide, reject_19_9 t ht h⟩
  · exact ⟨3, by decide, reject_19_12 t ht h⟩
  · exact ⟨2, by decide, reject_19_14 t ht h⟩
  · exact ⟨4, by decide, reject_19_15 t ht h⟩
  · exact ⟨0, by decide, reject_19_16 t ht h⟩
  · exact ⟨1, by decide, reject_19_17 t ht h⟩
  · exact ⟨4, by decide, reject_31_1 t ht h⟩
  · exact ⟨3, by decide, reject_31_2 t ht h⟩
  · exact ⟨2, by decide, reject_31_6 t ht h⟩
  · exact ⟨0, by decide, reject_31_8 t ht h⟩
  · exact ⟨4, by decide, reject_31_9 t ht h⟩
  · exact ⟨1, by decide, reject_31_11 t ht h⟩
  · exact ⟨3, by decide, reject_31_14 t ht h⟩
  · exact ⟨3, by decide, reject_31_16 t ht h⟩
  · exact ⟨1, by decide, reject_31_19 t ht h⟩
  · exact ⟨4, by decide, reject_31_21 t ht h⟩
  · exact ⟨0, by decide, reject_31_22 t ht h⟩
  · exact ⟨2, by decide, reject_31_24 t ht h⟩
  · exact ⟨3, by decide, reject_31_28 t ht h⟩
  · exact ⟨4, by decide, reject_31_29 t ht h⟩

theorem run_of_failure {n j : ℕ}
    (h : ¬ karttunenStep (karttunenValue n j)) :
    ∃ k ≤ j, karttunenRun n k := by
  classical
  let P := fun k => ¬ karttunenStep (karttunenValue n k)
  have hex : ∃ k, P k := ⟨j, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, ?_, Nat.find_spec hex⟩
  intro i hi
  by_contra bad
  exact Nat.find_min hex hi bad

theorem wheel_run (t : ℕ) (ht : 4 ≤ t) (hit : wheelHit t) :
    ∃ k : ℕ, k ≤ 4 ∧ karttunenRun (3*t+1) k := by
  obtain ⟨j, hj, bad⟩ := wheel_failure t ht hit
  obtain ⟨k, hk, run⟩ := run_of_failure bad
  exact ⟨k, by omega, run⟩


theorem immediate_stop_off_residue (n : ℕ) (h : n % 3 ≠ 1) :
    karttunenRun n 0 := by
  refine ⟨fun j hj => (Nat.not_lt_zero j hj).elim, ?_⟩
  change ¬ (3 ∣ n^2+n+1 ∧ Nat.Prime ((n^2+n+1)/3))
  intro hs
  have he : n ≡ n % 3 [MOD 3] := by
    change n % 3 = n % 3 % 3
    rw [Nat.mod_mod]
  have hh := ((he.pow 2).add he).add (Nat.ModEq.refl 1)
  have hd := (hh.dvd_iff (dvd_refl 3)).mp hs.1
  have hm : n % 3 = 0 ∨ n % 3 = 2 := by omega
  rcases hm with hm | hm <;> rw [hm] at hd <;> norm_num at hd


def sieveConjunction : Prop :=
  karttunenRun 41041447 5 ∧
  ∀ n : ℕ, n < 41041447 → ∃ k : ℕ, k ≤ 4 ∧ karttunenRun n k

theorem minimality_reduction :
    sieveConjunction ↔
    karttunenRun 41041447 5 ∧
      ∀ t : ℕ, t < 13680482 → (4 ≤ t → ¬ wheelHit t) →
        ∃ k : ℕ, k ≤ 4 ∧ karttunenRun (3*t+1) k := by
  constructor
  · intro H
    exact ⟨H.1, fun t ht _ => H.2 (3*t+1) (by omega)⟩
  · rintro ⟨h, small⟩
    refine ⟨h, ?_⟩
    intro n hn
    by_cases hm : n % 3 = 1
    · let t := n/3
      have e : n = 3*t+1 := by unfold t; omega
      rw [e]
      by_cases hit : 4 ≤ t ∧ wheelHit t
      · exact wheel_run t hit.1 hit.2
      · exact small t (by omega) (fun h1 h2 => hit ⟨h1,h2⟩)
    · exact ⟨0, by decide, immediate_stop_off_residue n hm⟩


theorem initial_exceptions (t : ℕ) (h : t < 4) :
    ∃ k : ℕ, k ≤ 4 ∧ karttunenRun (3*t+1) k := by
  suffices hh : ∃ j < 5, ¬ karttunenStep (karttunenValue (3*t+1) j) by
    obtain ⟨j, hj, bad⟩ := hh
    obtain ⟨k, hk, run⟩ := run_of_failure bad
    exact ⟨k, by omega, run⟩
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, fun h => Nat.not_prime_one h.2⟩
  · exact ⟨4, by decide, fun h => (by norm_num : ¬ Nat.Prime 9790327) h.2⟩
  · exact ⟨3, by decide, fun h => (by norm_num : ¬ Nat.Prime 9790327) h.2⟩
  · exact ⟨1, by decide, fun h => (by norm_num : ¬ Nat.Prime 469) h.2⟩

theorem reduced_to_wheel_survivors :
    sieveConjunction ↔
    karttunenRun 41041447 5 ∧
      ∀ t : ℕ, 4 ≤ t → t < 13680482 → ¬ wheelHit t →
        ∃ k : ℕ, k ≤ 4 ∧ karttunenRun (3*t+1) k := by
  rw [minimality_reduction]
  constructor
  · rintro ⟨h, f⟩
    exact ⟨h, fun t _ ht hn => f t ht (fun _ => hn)⟩
  · rintro ⟨h, f⟩
    refine ⟨h, ?_⟩
    intro t ht hn
    by_cases he : 4 ≤ t
    · exact f t he ht (hn he)
    · exact initial_exceptions t (by omega)
