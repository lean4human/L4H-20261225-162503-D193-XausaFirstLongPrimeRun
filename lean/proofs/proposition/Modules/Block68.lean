import Sparse

namespace Block68
def b0 : List PrimeBatch := [
  ⟨7,6,[⟨7,1,0⟩, ⟨7,3,1⟩, ⟨7,5,0⟩]⟩,
  ⟨13,5,[⟨13,4,1⟩, ⟨13,5,0⟩, ⟨13,7,0⟩, ⟨13,8,1⟩]⟩,
  ⟨19,4,[⟨19,1,1⟩, ⟨19,2,0⟩, ⟨19,3,4⟩, ⟨19,4,2⟩, ⟨19,6,3⟩, ⟨19,9,3⟩, ⟨19,12,3⟩, ⟨19,14,2⟩, ⟨19,15,4⟩, ⟨19,16,0⟩, ⟨19,17,1⟩]⟩,
  ⟨31,4,[⟨31,2,3⟩, ⟨31,8,0⟩, ⟨31,9,4⟩, ⟨31,14,3⟩, ⟨31,16,3⟩, ⟨31,19,1⟩, ⟨31,21,4⟩, ⟨31,22,0⟩, ⟨31,24,2⟩, ⟨31,28,3⟩, ⟨31,29,4⟩]⟩,
  ⟨37,3,[⟨37,33,0⟩]⟩,
  ⟨43,3,[⟨43,26,0⟩]⟩,
  ⟨67,2,[⟨67,31,1⟩, ⟨67,54,0⟩]⟩,
  ⟨73,2,[⟨73,16,3⟩, ⟨73,24,4⟩]⟩,
  ⟨79,2,[⟨79,21,3⟩, ⟨79,40,1⟩]⟩,
  ⟨127,2,[⟨127,60,4⟩, ⟨127,120,0⟩]⟩,
  ⟨139,1,[⟨139,78,0⟩]⟩,
  ⟨157,1,[⟨157,139,2⟩]⟩,
  ⟨163,1,[⟨163,19,0⟩]⟩,
  ⟨199,1,[⟨199,116,3⟩]⟩]
theorem b0_ok : b0.all (fun r => r.validAt 68) = true := by decide +kernel
def batches : List PrimeBatch := b0
theorem valid : batches.all (fun r => r.validAt 68) = true := by
  exact b0_ok
def rest : ℕ := 0x82040000000000000200000000000000000000000002000000000
theorem covered : (combinedMask 68 batches ||| rest) % 2^256 = 2^256 - 1 := by decide +kernel
theorem eliminated (i : ℕ) (hi : i < 256) (hm : rest.testBit i ≠ true) :
    ∃ k ≤ 4, karttunenRun (3*(68+i)+1) k :=
  grouped_window 68 256 rest batches valid covered i hi hm
def kept : List ℕ := [105, 209, 266, 273, 279]
theorem window_reduction (t : ℕ) (hl : 68 ≤ t) (hu : t < 324) :
    t ∈ kept ∨ ∃ k ≤ 4, karttunenRun (3*t+1) k :=
  reduce_block 68 256 rest batches kept valid covered
    (by decide +kernel) (by decide +kernel) t hl hu

end Block68
