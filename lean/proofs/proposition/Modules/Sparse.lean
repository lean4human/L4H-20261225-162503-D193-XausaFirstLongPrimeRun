import Grouped

def survivorBits (lo : ℕ) : List ℕ → ℕ
  | [] => 0
  | t::ts => (1 <<< (t-lo)) ||| survivorBits lo ts

theorem bits_sound (lo i : ℕ) (s : List ℕ)
    (hs : s.all (fun t => decide (lo ≤ t)) = true)
    (h : (survivorBits lo s).testBit i = true) :
    lo+i ∈ s := by
  induction s with
  | nil => simp [survivorBits] at h
  | cons t ts ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [survivorBits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hb
    · rw [Nat.testBit_shiftLeft] at ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      have hz : i-(t-lo) = 0 := by
        by_contra hn
        have hc : 2 ≤ 2^(i-(t-lo)) :=
          Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ i-(t-lo))
        have hf : (1 : ℕ).testBit (i-(t-lo)) = false := Nat.testBit_lt_two_pow (by omega)
        simp [hf] at ha
      exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons.mpr (Or.inr (ih hs.2 hb))

theorem reduce_block (lo width out : ℕ) (bs : List PrimeBatch) (s : List ℕ)
    (valid : bs.all (fun b => b.validAt lo) = true)
    (cover : (combinedMask lo bs ||| out) % 2^width = 2^width - 1)
    (hs : s.all (fun t => decide (lo ≤ t)) = true)
    (word : survivorBits lo s = out)
    (t : ℕ) (hl : lo ≤ t) (hu : t < lo + width) :
    t ∈ s ∨ ∃ k ≤ 4, karttunenRun (3*t+1) k := by
  by_cases h : out.testBit (t-lo) = true
  · rw [← word] at h
    have he := bits_sound lo (t-lo) s hs h
    rw [Nat.add_sub_of_le hl] at he
    exact Or.inl he
  · have he := grouped_window lo width out bs valid cover (t-lo) (by omega) h
    rw [Nat.add_sub_of_le hl] at he
    exact Or.inr he

theorem bits_join (lo : ℕ) (xs ys : List ℕ) :
    survivorBits lo (xs ++ ys) = survivorBits lo xs ||| survivorBits lo ys := by
  induction xs with
  | nil => simp [survivorBits]
  | cons a xs ih =>
    rw [List.cons_append, survivorBits, ih, survivorBits, Nat.or_assoc]

theorem reduce_sparse (lo width : ℕ) (bs : List PrimeBatch) (s : List ℕ)
    (valid : bs.all (fun b => b.validAt lo) = true)
    (cover : (combinedMask lo bs ||| survivorBits lo s) % 2^width = 2^width - 1)
    (hs : s.all (fun t => decide (lo ≤ t)) = true)
    (t : ℕ) (hl : lo ≤ t) (hu : t < lo + width) :
    t ∈ s ∨ ∃ k ≤ 4, karttunenRun (3*t+1) k :=
  reduce_block lo width (survivorBits lo s) bs s valid cover hs rfl t hl hu
