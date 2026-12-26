import RuleCheck

def lumpMask (lo : ℕ) : List ResidueRule → ℕ
  | [] => 0
  | r::rs => (1 <<< orbitOffset r lo) ||| lumpMask lo rs

theorem lump_reject (lo i p : ℕ) (rs : List ResidueRule)
    (hv : rs.all (fun r => r.windowOK lo && decide (r.divisor = p)) = true)
    (hit : (lumpMask lo rs).testBit (i%p) = true) :
    ∃ k ≤ 4, karttunenRun (3*(lo+i)+1) k := by
  induction rs with
  | nil => simp [lumpMask] at hit
  | cons r rs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    rw [lumpMask, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with ha | hb
    · have h := hv.1
      simp only [ResidueRule.windowOK, Bool.and_eq_true, decide_eq_true_eq] at h
      have ep := h.2
      subst p
      have hp : 0 < r.divisor := by have := h.1.2.1; omega
      have he : i % r.divisor = orbitOffset r lo := by
        rw [Nat.testBit_shiftLeft] at ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
        have hz : i % r.divisor - orbitOffset r lo = 0 := by
          by_contra hn
          have hc : 2 ≤ 2^(i % r.divisor - orbitOffset r lo) :=
            Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
              (by omega : 1 ≤ i % r.divisor - orbitOffset r lo)
          have hf : (1 : ℕ).testBit (i % r.divisor - orbitOffset r lo) = false :=
            Nat.testBit_lt_two_pow (by omega)
          simp [hf] at ha
        omega
      have happ : r.applies (lo+i) = true := by
        simp only [ResidueRule.applies, decide_eq_true_eq]
        exact ⟨(remainder_match hp h.1.2.1).2 he, by have := h.1.2.2; omega⟩
      obtain ⟨j,hj,bad⟩ := r.reject h.1.1 _ happ
      obtain ⟨k,hk,run⟩ := run_of_failure bad
      exact ⟨k, by omega, run⟩
    · exact ih hv.2 hb

structure PrimeBatch where
  p : ℕ
  repeats : ℕ
  entries : List ResidueRule

def PrimeBatch.validAt (b : PrimeBatch) (lo : ℕ) : Bool :=
  b.entries.all fun r => r.windowOK lo && decide (r.divisor = b.p)

def PrimeBatch.maskAt (b : PrimeBatch) (lo : ℕ) : ℕ :=
  repeatMask ((lumpMask lo b.entries) % 2^b.p) b.p b.repeats

def combinedMask (lo : ℕ) : List PrimeBatch → ℕ
  | [] => 0
  | b::bs => b.maskAt lo ||| combinedMask lo bs

theorem combined_sound (lo i : ℕ) (bs : List PrimeBatch)
    (hv : bs.all (fun b => b.validAt lo) = true)
    (hit : (combinedMask lo bs).testBit i = true) :
    ∃ k ≤ 4, karttunenRun (3*(lo+i)+1) k := by
  induction bs with
  | nil => simp [combinedMask] at hit
  | cons b bs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    rw [combinedMask, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with ha | hb
    · unfold PrimeBatch.maskAt at ha
      rw [periodic_bit (Nat.mod_lt _ (Nat.two_pow_pos _)), Bool.and_eq_true,
        Nat.testBit_mod_two_pow, Bool.and_eq_true] at ha
      exact lump_reject lo i b.p b.entries hv.1 ha.2.2
    · exact ih hv.2 hb

theorem grouped_window (lo width out : ℕ) (bs : List PrimeBatch)
    (valid : bs.all (fun b => b.validAt lo) = true)
    (cover : (combinedMask lo bs ||| out) % 2^width = 2^width - 1)
    (i : ℕ) (hi : i < width) (miss : out.testBit i ≠ true) :
    ∃ k ≤ 4, karttunenRun (3*(lo+i)+1) k := by
  have h := congrArg (fun x : ℕ => x.testBit i) cover
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi, decide_true,
    Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at h
  exact combined_sound lo i bs valid (h.resolve_right miss)
