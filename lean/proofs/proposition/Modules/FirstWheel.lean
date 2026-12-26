import Residues

theorem reject_7_1 (t : ℕ) (ht : 4 ≤ t) (h : t % 7 = 1) :
    ¬ karttunenStep (karttunenValue (3*t+1) 0) := by
  apply residue_reject (p := 7) (r := 1) (by decide) h
  · change 7 < 3 * (residueStep^[1]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    omega
  · decide +kernel

theorem reject_7_3 (t : ℕ) (ht : 4 ≤ t) (h : t % 7 = 3) :
    ¬ karttunenStep (karttunenValue (3*t+1) 1) := by
  apply residue_reject (p := 7) (r := 3) (by decide) h
  · change 7 < 3 * (residueStep^[2]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_7_5 (t : ℕ) (ht : 4 ≤ t) (h : t % 7 = 5) :
    ¬ karttunenStep (karttunenValue (3*t+1) 0) := by
  apply residue_reject (p := 7) (r := 5) (by decide) h
  · change 7 < 3 * (residueStep^[1]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    omega
  · decide +kernel

theorem reject_13_4 (t : ℕ) (ht : 4 ≤ t) (h : t % 13 = 4) :
    ¬ karttunenStep (karttunenValue (3*t+1) 1) := by
  apply residue_reject (p := 13) (r := 4) (by decide) h
  · change 13 < 3 * (residueStep^[2]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_13_5 (t : ℕ) (ht : 4 ≤ t) (h : t % 13 = 5) :
    ¬ karttunenStep (karttunenValue (3*t+1) 0) := by
  apply residue_reject (p := 13) (r := 5) (by decide) h
  · change 13 < 3 * (residueStep^[1]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    omega
  · decide +kernel

theorem reject_13_7 (t : ℕ) (ht : 4 ≤ t) (h : t % 13 = 7) :
    ¬ karttunenStep (karttunenValue (3*t+1) 0) := by
  apply residue_reject (p := 13) (r := 7) (by decide) h
  · change 13 < 3 * (residueStep^[1]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    omega
  · decide +kernel

theorem reject_13_8 (t : ℕ) (ht : 4 ≤ t) (h : t % 13 = 8) :
    ¬ karttunenStep (karttunenValue (3*t+1) 1) := by
  apply residue_reject (p := 13) (r := 8) (by decide) h
  · change 13 < 3 * (residueStep^[2]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_19_1 (t : ℕ) (ht : 4 ≤ t) (h : t % 19 = 1) :
    ¬ karttunenStep (karttunenValue (3*t+1) 1) := by
  apply residue_reject (p := 19) (r := 1) (by decide) h
  · change 19 < 3 * (residueStep^[2]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_19_2 (t : ℕ) (ht : 4 ≤ t) (h : t % 19 = 2) :
    ¬ karttunenStep (karttunenValue (3*t+1) 0) := by
  apply residue_reject (p := 19) (r := 2) (by decide) h
  · change 19 < 3 * (residueStep^[1]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    omega
  · decide +kernel

theorem reject_19_3 (t : ℕ) (ht : 4 ≤ t) (h : t % 19 = 3) :
    ¬ karttunenStep (karttunenValue (3*t+1) 4) := by
  apply residue_reject (p := 19) (r := 3) (by decide) h
  · change 19 < 3 * (residueStep^[5]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h5 : (residueStep^[4]) t ≤ (residueStep^[5]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_19_4 (t : ℕ) (ht : 4 ≤ t) (h : t % 19 = 4) :
    ¬ karttunenStep (karttunenValue (3*t+1) 2) := by
  apply residue_reject (p := 19) (r := 4) (by decide) h
  · change 19 < 3 * (residueStep^[3]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_19_6 (t : ℕ) (ht : 4 ≤ t) (h : t % 19 = 6) :
    ¬ karttunenStep (karttunenValue (3*t+1) 3) := by
  apply residue_reject (p := 19) (r := 6) (by decide) h
  · change 19 < 3 * (residueStep^[4]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_19_9 (t : ℕ) (ht : 4 ≤ t) (h : t % 19 = 9) :
    ¬ karttunenStep (karttunenValue (3*t+1) 3) := by
  apply residue_reject (p := 19) (r := 9) (by decide) h
  · change 19 < 3 * (residueStep^[4]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_19_12 (t : ℕ) (ht : 4 ≤ t) (h : t % 19 = 12) :
    ¬ karttunenStep (karttunenValue (3*t+1) 3) := by
  apply residue_reject (p := 19) (r := 12) (by decide) h
  · change 19 < 3 * (residueStep^[4]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_19_14 (t : ℕ) (ht : 4 ≤ t) (h : t % 19 = 14) :
    ¬ karttunenStep (karttunenValue (3*t+1) 2) := by
  apply residue_reject (p := 19) (r := 14) (by decide) h
  · change 19 < 3 * (residueStep^[3]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_19_15 (t : ℕ) (ht : 4 ≤ t) (h : t % 19 = 15) :
    ¬ karttunenStep (karttunenValue (3*t+1) 4) := by
  apply residue_reject (p := 19) (r := 15) (by decide) h
  · change 19 < 3 * (residueStep^[5]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h5 : (residueStep^[4]) t ≤ (residueStep^[5]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_19_16 (t : ℕ) (ht : 4 ≤ t) (h : t % 19 = 16) :
    ¬ karttunenStep (karttunenValue (3*t+1) 0) := by
  apply residue_reject (p := 19) (r := 16) (by decide) h
  · change 19 < 3 * (residueStep^[1]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    omega
  · decide +kernel

theorem reject_19_17 (t : ℕ) (ht : 4 ≤ t) (h : t % 19 = 17) :
    ¬ karttunenStep (karttunenValue (3*t+1) 1) := by
  apply residue_reject (p := 19) (r := 17) (by decide) h
  · change 19 < 3 * (residueStep^[2]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_1 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 1) :
    ¬ karttunenStep (karttunenValue (3*t+1) 4) := by
  apply residue_reject (p := 31) (r := 1) (by decide) h
  · change 31 < 3 * (residueStep^[5]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h5 : (residueStep^[4]) t ≤ (residueStep^[5]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_2 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 2) :
    ¬ karttunenStep (karttunenValue (3*t+1) 3) := by
  apply residue_reject (p := 31) (r := 2) (by decide) h
  · change 31 < 3 * (residueStep^[4]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_6 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 6) :
    ¬ karttunenStep (karttunenValue (3*t+1) 2) := by
  apply residue_reject (p := 31) (r := 6) (by decide) h
  · change 31 < 3 * (residueStep^[3]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_8 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 8) :
    ¬ karttunenStep (karttunenValue (3*t+1) 0) := by
  apply residue_reject (p := 31) (r := 8) (by decide) h
  · change 31 < 3 * (residueStep^[1]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    omega
  · decide +kernel

theorem reject_31_9 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 9) :
    ¬ karttunenStep (karttunenValue (3*t+1) 4) := by
  apply residue_reject (p := 31) (r := 9) (by decide) h
  · change 31 < 3 * (residueStep^[5]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h5 : (residueStep^[4]) t ≤ (residueStep^[5]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_11 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 11) :
    ¬ karttunenStep (karttunenValue (3*t+1) 1) := by
  apply residue_reject (p := 31) (r := 11) (by decide) h
  · change 31 < 3 * (residueStep^[2]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_14 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 14) :
    ¬ karttunenStep (karttunenValue (3*t+1) 3) := by
  apply residue_reject (p := 31) (r := 14) (by decide) h
  · change 31 < 3 * (residueStep^[4]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_16 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 16) :
    ¬ karttunenStep (karttunenValue (3*t+1) 3) := by
  apply residue_reject (p := 31) (r := 16) (by decide) h
  · change 31 < 3 * (residueStep^[4]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_19 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 19) :
    ¬ karttunenStep (karttunenValue (3*t+1) 1) := by
  apply residue_reject (p := 31) (r := 19) (by decide) h
  · change 31 < 3 * (residueStep^[2]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_21 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 21) :
    ¬ karttunenStep (karttunenValue (3*t+1) 4) := by
  apply residue_reject (p := 31) (r := 21) (by decide) h
  · change 31 < 3 * (residueStep^[5]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h5 : (residueStep^[4]) t ≤ (residueStep^[5]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_22 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 22) :
    ¬ karttunenStep (karttunenValue (3*t+1) 0) := by
  apply residue_reject (p := 31) (r := 22) (by decide) h
  · change 31 < 3 * (residueStep^[1]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    omega
  · decide +kernel

theorem reject_31_24 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 24) :
    ¬ karttunenStep (karttunenValue (3*t+1) 2) := by
  apply residue_reject (p := 31) (r := 24) (by decide) h
  · change 31 < 3 * (residueStep^[3]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_28 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 28) :
    ¬ karttunenStep (karttunenValue (3*t+1) 3) := by
  apply residue_reject (p := 31) (r := 28) (by decide) h
  · change 31 < 3 * (residueStep^[4]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel

theorem reject_31_29 (t : ℕ) (ht : 4 ≤ t) (h : t % 31 = 29) :
    ¬ karttunenStep (karttunenValue (3*t+1) 4) := by
  apply residue_reject (p := 31) (r := 29) (by decide) h
  · change 31 < 3 * (residueStep^[5]) t + 1
    have h0 : 16 ≤ t*t := Nat.mul_le_mul ht ht
    have h1 : t*t ≤ (residueStep^[1]) t := Nat.mul_le_mul_left t (Nat.le_succ t)
    have h2 : (residueStep^[1]) t ≤ (residueStep^[2]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (residueStep^[2]) t ≤ (residueStep^[3]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (residueStep^[3]) t ≤ (residueStep^[4]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h5 : (residueStep^[4]) t ≤ (residueStep^[5]) t :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · decide +kernel
