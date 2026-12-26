import LastCandidates
import HeadExtras
import Sparse

namespace D193
def stopped (t : ℕ) : Prop := ∃ k ≤ 4, karttunenRun (3*t+1) k

theorem row_stop (j : ℕ) (hj : j < LastD193.chunks.length) (t : ℕ)
    (h : t ∈ (LastD193.chunks[j].map Prod.fst)) : stopped t := by
  apply LastD193.lastCandidates_verified t
  exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hj, h⟩

theorem segment_stop (xs : List ℕ) (h : ∀ a ∈ xs, stopped a)
    (off sz : ℕ) (t : ℕ) (ht : t ∈ (xs.drop off).take sz) : stopped t :=
  h t (List.mem_of_mem_drop (List.mem_of_mem_take ht))

theorem merge_stop (xs ys : List ℕ)
    (a : ∀ t ∈ xs, stopped t) (b : ∀ t ∈ ys, stopped t) :
    ∀ t ∈ xs ++ ys, stopped t := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact a _ h
  · exact b _ h

theorem check_kept (xs ys : List ℕ) (hs : (xs == ys) = true)
    (h : ∀ t ∈ ys, stopped t) : ∀ t ∈ xs, stopped t := by
  rw [eq_of_beq hs]
  exact h
end D193
