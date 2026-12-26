import Sparse

namespace Block4
def b0 : List PrimeBatch := [
  ⟨7,4,[⟨7,1,0⟩, ⟨7,3,1⟩, ⟨7,5,0⟩]⟩]
theorem b0_ok : b0.all (fun r => r.validAt 4) = true := by decide +kernel
def batches : List PrimeBatch := b0
theorem valid : batches.all (fun r => r.validAt 4) = true := by
  exact b0_ok
def rest : ℕ := 0xad5ab56ad5ab56ad
theorem covered : (combinedMask 4 batches ||| rest) % 2^64 = 2^64 - 1 := by decide +kernel
theorem eliminated (i : ℕ) (hi : i < 64) (hm : rest.testBit i ≠ true) :
    ∃ k ≤ 4, karttunenRun (3*(4+i)+1) k :=
  grouped_window 4 64 rest batches valid covered i hi hm
def kept : List ℕ := [4, 6, 7, 9, 11, 13, 14, 16, 18, 20, 21, 23, 25, 27, 28, 30, 32, 34, 35, 37, 39, 41, 42, 44, 46, 48, 49, 51, 53, 55, 56, 58, 60, 62, 63, 65, 67]
theorem window_reduction (t : ℕ) (hl : 4 ≤ t) (hu : t < 68) :
    t ∈ kept ∨ ∃ k ≤ 4, karttunenRun (3*t+1) k :=
  reduce_block 4 64 rest batches kept valid covered
    (by decide +kernel) (by decide +kernel) t hl hu

end Block4
