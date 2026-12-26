import PeriodData

structure ResidueRule where
  divisor : ℕ
  remainder : ℕ
  step : ℕ

def ResidueRule.valid (r : ResidueRule) : Bool :=
  decide (1 < r.divisor ∧ r.step < 5 ∧
    r.divisor ∣ 3 * (residueStep^[r.step+1]) r.remainder + 1)

def ResidueRule.applies (r : ResidueRule) (t : ℕ) : Bool :=
  decide (t % r.divisor = r.remainder ∧ r.divisor < 3*t+1)

theorem residueStep_ge (t : ℕ) : t ≤ residueStep t :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem iterate_residue_ge (t j : ℕ) : t ≤ (residueStep^[j]) t := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (residueStep_ge _)

theorem ResidueRule.reject (r : ResidueRule) (hv : r.valid = true)
    (t : ℕ) (ha : r.applies t = true) :
    ∃ j < 5, ¬ karttunenStep (karttunenValue (3*t+1) j) := by
  simp only [ResidueRule.valid, decide_eq_true_eq] at hv
  simp only [ResidueRule.applies, decide_eq_true_eq] at ha
  refine ⟨r.step, hv.2.1, residue_reject hv.1 ha.1 ?_ hv.2.2⟩
  exact ha.2.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left 3
    (iterate_residue_ge t (r.step+1))) 1)

theorem rule_list_stop (rules : List ResidueRule) (h : rules.all ResidueRule.valid = true)
    (t : ℕ) (hit : rules.any (fun r => r.applies t) = true) :
    ∃ k ≤ 4, karttunenRun (3*t+1) k := by
  obtain ⟨r, hr, ha⟩ := List.any_eq_true.mp hit
  obtain ⟨j, hj, bad⟩ := r.reject (List.all_eq_true.mp h r hr) t ha
  obtain ⟨k, hk, run⟩ := run_of_failure bad
  exact ⟨k, by omega, run⟩


def ruleMask (r : ResidueRule) : ℕ := 1 <<< r.remainder

def orbitOffset (r : ResidueRule) (lo : ℕ) : ℕ :=
  (r.remainder + r.divisor - lo % r.divisor) % r.divisor

theorem remainder_match {p r a i : ℕ} (hp : 0 < p) (hr : r < p) :
    (a+i) % p = r ↔ i % p = (r+p-a%p)%p := by
  have ha := Nat.mod_lt a hp
  have hi := Nat.mod_lt i hp
  have h0 : (a+i) % p = (a%p+i%p)%p := Nat.add_mod _ _ _
  rw [h0]
  have hm (x : ℕ) (hx : x < p+p) :
      x % p = if x < p then x else x-p := by
    split
    · exact Nat.mod_eq_of_lt ‹x < p›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hm (a%p+i%p) (by omega), hm (r+p-a%p) (by omega)]
  split <;> split <;> omega

theorem ruleShift_valid (r : ResidueRule) (hv : r.valid = true)
    (lo i : ℕ) (hr : r.remainder < r.divisor)
    (hl : r.divisor < 3*lo+1)
    (hit : (repeatMask (1 <<< orbitOffset r lo) r.divisor 16).testBit i = true) :
    ∃ k ≤ 4, karttunenRun (3*(lo+i)+1) k := by
  have hp : 0 < r.divisor := by
    simp only [ResidueRule.valid, decide_eq_true_eq] at hv
    omega
  have hm : (1 <<< orbitOffset r lo) < 2^r.divisor := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hp)
  rw [periodic_bit hm, Bool.and_eq_true] at hit
  have he : i % r.divisor = orbitOffset r lo := by
    have h := hit.2
    rw [Nat.testBit_shiftLeft] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hh : i % r.divisor - orbitOffset r lo = 0 := by
      by_contra hn
      have hf : (1 : ℕ).testBit (i % r.divisor - orbitOffset r lo) = false :=
        Nat.testBit_lt_two_pow (by
          have : 2 ≤ 2^(i % r.divisor - orbitOffset r lo) :=
            Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ i % r.divisor - orbitOffset r lo)
          omega)
      simp [hf] at h
    omega
  have happ : r.applies (lo+i) = true := by
    simp only [ResidueRule.applies, decide_eq_true_eq]
    exact ⟨(remainder_match hp hr).2 he, by omega⟩
  obtain ⟨j,hj,bad⟩ := r.reject hv _ happ
  obtain ⟨k,hk,run⟩ := run_of_failure bad
  exact ⟨k, by omega, run⟩

def ResidueRule.windowOK (r : ResidueRule) (lo : ℕ) : Bool :=
  r.valid && decide (r.remainder < r.divisor ∧ r.divisor < 3*lo+1)

def windowMask (lo : ℕ) : List ResidueRule → ℕ
  | [] => 0
  | r::rs => repeatMask (1 <<< orbitOffset r lo) r.divisor 16 ||| windowMask lo rs

theorem window_mask_sound (lo i : ℕ) (rs : List ResidueRule)
    (hv : rs.all (fun r => r.windowOK lo) = true)
    (hit : (windowMask lo rs).testBit i = true) :
    ∃ k ≤ 4, karttunenRun (3*(lo+i)+1) k := by
  induction rs with
  | nil => simp [windowMask] at hit
  | cons r rs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    rw [windowMask, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with ha | hb
    · have h := hv.1
      simp only [ResidueRule.windowOK, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ruleShift_valid r h.1 lo i h.2.1 h.2.2 ha
    · exact ih hv.2 hb

theorem block_lift (lo width out : ℕ) (rs : List ResidueRule)
    (valid : rs.all (fun r => r.windowOK lo) = true)
    (cover : (windowMask lo rs ||| out) % 2^width = 2^width - 1)
    (i : ℕ) (hi : i < width) (miss : out.testBit i ≠ true) :
    ∃ k ≤ 4, karttunenRun (3*(lo+i)+1) k := by
  have h := congrArg (fun x : ℕ => x.testBit i) cover
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi, decide_true,
    Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at h
  exact window_mask_sound lo i rs valid (h.resolve_right miss)
