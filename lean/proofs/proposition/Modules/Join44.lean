import Glue
import Block11463599
import Block11763599
import Block12063599
import Block12363599

namespace D193
theorem window11463599 (t : ℕ) (hl : 11463599 ≤ t) (hu : t < 11763599) : stopped t := by
  rcases Block11463599.window_reduction t hl hu with hm | hr
  · exact check_kept Block11463599.kept ((((List.map Prod.fst (LastD193.chunks[71]'(by decide))).drop 5).take 251) ++ (((List.map Prod.fst (LastD193.chunks[72]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[73]'(by decide))).drop 0).take 3)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 71 (by decide)) 5 251) (segment_stop _ (row_stop 72 (by decide)) 0 256)) (segment_stop _ (row_stop 73 (by decide)) 0 3)) t hm
  · exact hr

theorem window11763599 (t : ℕ) (hl : 11763599 ≤ t) (hu : t < 12063599) : stopped t := by
  rcases Block11763599.window_reduction t hl hu with hm | hr
  · exact check_kept Block11763599.kept ((((List.map Prod.fst (LastD193.chunks[73]'(by decide))).drop 3).take 253) ++ (((List.map Prod.fst (LastD193.chunks[74]'(by decide))).drop 0).take 206)) (by decide +kernel)
      (merge_stop _ _ (segment_stop _ (row_stop 73 (by decide)) 3 253) (segment_stop _ (row_stop 74 (by decide)) 0 206)) t hm
  · exact hr

theorem window12063599 (t : ℕ) (hl : 12063599 ≤ t) (hu : t < 12363599) : stopped t := by
  rcases Block12063599.window_reduction t hl hu with hm | hr
  · exact check_kept Block12063599.kept ((((List.map Prod.fst (LastD193.chunks[74]'(by decide))).drop 206).take 50) ++ (((List.map Prod.fst (LastD193.chunks[75]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[76]'(by decide))).drop 0).take 137)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 74 (by decide)) 206 50) (segment_stop _ (row_stop 75 (by decide)) 0 256)) (segment_stop _ (row_stop 76 (by decide)) 0 137)) t hm
  · exact hr

theorem window12363599 (t : ℕ) (hl : 12363599 ≤ t) (hu : t < 12663599) : stopped t := by
  rcases Block12363599.window_reduction t hl hu with hm | hr
  · exact check_kept Block12363599.kept ((((List.map Prod.fst (LastD193.chunks[76]'(by decide))).drop 137).take 119) ++ (((List.map Prod.fst (LastD193.chunks[77]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[78]'(by decide))).drop 0).take 126)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 76 (by decide)) 137 119) (segment_stop _ (row_stop 77 (by decide)) 0 256)) (segment_stop _ (row_stop 78 (by decide)) 0 126)) t hm
  · exact hr

theorem region44 (t : ℕ) (hl : 11463599 ≤ t) (hu : t < 12663599) : stopped t := by
  by_cases h11463599 : t < 11763599
  · exact window11463599 t (by omega) h11463599
  by_cases h11763599 : t < 12063599
  · exact window11763599 t (by omega) h11763599
  by_cases h12063599 : t < 12363599
  · exact window12063599 t (by omega) h12063599
  exact window12363599 t (by omega) hu

end D193
