import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic

namespace FiveD193

def power (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, n =>
    let z := power m a f (n/2)
    (z*z*a^(n%2)) % m

theorem power_cast (m a f n : ℕ) (h : n < 1 <<< f) :
    (power m a f n : ZMod m) = (a : ZMod m)^n := by
  rw [Nat.one_shiftLeft] at h
  induction f generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, power]
  | succ f ih =>
    rw [pow_succ] at h
    simp only [power, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
      ih (n/2) (by omega), ← pow_add]
    congr 1
    omega

theorem order_exponent {q d n : ℕ} (hq : q.Prime) (hd : d ≠ 0) (hn : n ≠ 0)
    (hdiv : d ∣ n) (hqd : q ∣ n) (hnot : ¬ d ∣ n/q) :
    n.factorization q ≤ d.factorization q := by
  by_contra! h
  have hpos : n/q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hqd) hq.pos).ne'
  apply hnot
  apply (Nat.factorization_le_iff_dvd hd hpos).mp
  rw [Nat.factorization_div hqd, hq.factorization, Finsupp.le_def]
  intro r
  have he := (Nat.factorization_le_iff_dvd hd hn).mpr hdiv r
  by_cases hr : q = r
  · subst r
    simpa using (show d.factorization q ≤ n.factorization q - 1 by omega)
  · simpa [Finsupp.single_apply, hr] using he

theorem partial_lucas (m F : ℕ) (hm : 1 < m) (hF : F ∣ m-1) (hsq : m < F^2)
    (checks : ∀ q, q.Prime → q ∣ F →
      ∃ a r : ℕ, (a : ZMod m)^(m-1) = 1 ∧
        (a : ZMod m)^((m-1)/q) = (r : ZMod m) ∧
        0 < r ∧ Nat.Coprime (r-1) m) : m.Prime := by
  by_contra hc
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m := Nat.minFac_dvd m
  let : Fact p.Prime := ⟨hp⟩
  have hF0 : F ≠ 0 := by
    intro he
    simp [he] at hsq
  have hp0 : p-1 ≠ 0 := by have := hp.two_le; omega
  have hm0 : m-1 ≠ 0 := by omega
  have hFp : F ∣ p-1 := by
    apply (Nat.factorization_le_iff_dvd hF0 hp0).mp
    intro q
    by_cases hqF : 0 < F.factorization q
    · have hq := Nat.prime_of_mem_primeFactors (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega : q ∈ F.primeFactors)
      have hqd := (hq.dvd_iff_one_le_factorization hF0).mpr hqF
      obtain ⟨a,r,ha,hr,hrpos,hcop⟩ := checks q hq hqd
      let A : ZMod p := a
      let φ := ZMod.castHom hpd (ZMod p)
      have h1 : A^(m-1) = 1 := by
        simpa only [A, map_pow, map_natCast, map_one] using congrArg φ ha
      have h2 : A^((m-1)/q) ≠ 1 := by
        intro e
        have hh : A^((m-1)/q) = (r : ZMod p) := by
          simpa only [A, map_pow, map_natCast] using congrArg φ hr
        have hz : ((r-1 : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one, ← hh, e, sub_self]
        have hd := (ZMod.natCast_eq_zero_iff (r-1) p).mp hz
        have hG := Nat.dvd_gcd hd hpd
        rw [hcop.gcd_eq_one] at hG
        exact hp.not_dvd_one hG
      have hOrdPos : orderOf A ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m-1, by omega, h1⟩)).ne'
      have hdiv := orderOf_dvd_of_pow_eq_one h1
      have hnot : ¬ orderOf A ∣ (m-1)/q := by
        intro h
        exact h2 (orderOf_dvd_iff_pow_eq_one.mp h)
      have hOrd := order_exponent hq hOrdPos hm0 hdiv (hqd.trans hF) hnot
      have ha0 : A ≠ 0 := by
        intro hh
        rw [hh, zero_pow hm0] at h1
        exact zero_ne_one h1
      have hsmall := (Nat.factorization_le_iff_dvd hOrdPos hp0).mpr
        (ZMod.orderOf_dvd_card_sub_one ha0)
      exact (((Nat.factorization_le_iff_dvd hF0 hm0).mpr hF) q).trans
        (hOrd.trans (hsmall q))
    · exact (Nat.eq_zero_of_not_pos hqF).symm ▸ Nat.zero_le _
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hFp
  have hbound := Nat.minFac_sq_le_self (show 0 < m by omega) hc
  exact (not_lt.mpr ((Nat.pow_le_pow_left (show F ≤ p by omega) 2).trans hbound)) hsq

end FiveD193
