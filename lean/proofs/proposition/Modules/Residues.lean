import Target
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

def residueStep (t : ℕ) : ℕ := t * (t + 1)

theorem residue_step_congr {p t u : ℕ} (h : t ≡ u [MOD p]) :
    residueStep t ≡ residueStep u [MOD p] :=
  h.mul (h.add (Nat.ModEq.refl 1))

theorem residue_orbit_congr {p t u : ℕ} (h : t ≡ u [MOD p]) (j : ℕ) :
    (residueStep^[j]) t ≡ (residueStep^[j]) u [MOD p] := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact residue_step_congr ih

theorem residue_orbit_divisible {p t r j : ℕ} (h : t % p = r % p)
    (hd : p ∣ 3 * (residueStep^[j]) r + 1) :
    p ∣ 3 * (residueStep^[j]) t + 1 := by
  have hc := (Nat.ModEq.refl (n := p) 3).mul (residue_orbit_congr h j)
  exact ((hc.add (Nat.ModEq.refl 1)).dvd_iff (dvd_refl p)).mpr hd

theorem orbit_start (t j : ℕ) :
    karttunenValue (3*t+1) j = 3 * (residueStep^[j]) t + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold karttunenValue at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hx (u : ℕ) :
        ((3*u+1)^2+(3*u+1)+1)/3 = 3 * residueStep u + 1 := by
      have h : (3*u+1)^2+(3*u+1)+1 = (3 * residueStep u + 1)*3 := by
        simp only [residueStep]
        ring
      rw [h]
      omega
    exact hx _

theorem residue_reject {p t r j : ℕ} (hp : 1 < p) (hr : t % p = r)
    (hb : p < 3 * (residueStep^[j+1]) t + 1)
    (hd : p ∣ 3 * (residueStep^[j+1]) r + 1) :
    ¬ karttunenStep (karttunenValue (3*t+1) j) := by
  intro h
  have hprime : Nat.Prime (karttunenValue (3*t+1) (j+1)) := by
    unfold karttunenValue
    rw [Function.iterate_succ_apply']
    exact h.2
  rw [orbit_start] at hprime
  have he : t % p = r % p := by
    rw [← hr, Nat.mod_mod]
  have hd' := residue_orbit_divisible (j := j+1) he hd
  rcases (Nat.dvd_prime hprime).mp hd' with h1 | h2 <;> omega
