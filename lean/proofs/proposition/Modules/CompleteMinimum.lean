import Join0
import Join4
import Join8
import Join12
import Join16
import Join20
import Join24
import Join28
import Join32
import Join36
import Join40
import Join44
import Join48

namespace D193
theorem all_stopped (t : ℕ) (ht : t < 13680482) : stopped t := by
  by_cases hs : t < 4
  · exact initial_exceptions t hs
  by_cases h4 : t < 3334
  · exact region0 t (by omega) h4
  by_cases h8 : t < 663599
  · exact region4 t (by omega) h8
  by_cases h12 : t < 1863599
  · exact region8 t (by omega) h12
  by_cases h16 : t < 3063599
  · exact region12 t (by omega) h16
  by_cases h20 : t < 4263599
  · exact region16 t (by omega) h20
  by_cases h24 : t < 5463599
  · exact region20 t (by omega) h24
  by_cases h28 : t < 6663599
  · exact region24 t (by omega) h28
  by_cases h32 : t < 7863599
  · exact region28 t (by omega) h32
  by_cases h36 : t < 9063599
  · exact region32 t (by omega) h36
  by_cases h40 : t < 10263599
  · exact region36 t (by omega) h40
  by_cases h44 : t < 11463599
  · exact region40 t (by omega) h44
  by_cases h48 : t < 12663599
  · exact region44 t (by omega) h48
  exact region48 t (by omega) ht

theorem smaller_starts (n : ℕ) (hn : n < 41041447) :
    ∃ k : ℕ, k ≤ 4 ∧ karttunenRun n k := by
  by_cases hr : n % 3 = 1
  · have he : n = 3*(n/3)+1 := by omega
    rw [he]
    exact all_stopped (n/3) (by omega)
  · exact ⟨0, by decide, immediate_stop_off_residue n hr⟩

end D193
