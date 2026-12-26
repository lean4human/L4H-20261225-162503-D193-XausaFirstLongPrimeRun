import Glue
import Block3063599
import Block3363599
import Block3663599
import Block3963599

namespace D193
theorem window3063599 (t : ℕ) (hl : 3063599 ≤ t) (hu : t < 3363599) : stopped t := by
  rcases Block3063599.window_reduction t hl hu with hm | hr
  · exact check_kept Block3063599.kept ((((List.map Prod.fst (LastD193.chunks[19]'(by decide))).drop 89).take 167) ++ (((List.map Prod.fst (LastD193.chunks[20]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[21]'(by decide))).drop 0).take 51)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 19 (by decide)) 89 167) (segment_stop _ (row_stop 20 (by decide)) 0 256)) (segment_stop _ (row_stop 21 (by decide)) 0 51)) t hm
  · exact hr

theorem window3363599 (t : ℕ) (hl : 3363599 ≤ t) (hu : t < 3663599) : stopped t := by
  rcases Block3363599.window_reduction t hl hu with hm | hr
  · exact check_kept Block3363599.kept ((((List.map Prod.fst (LastD193.chunks[21]'(by decide))).drop 51).take 205) ++ (((List.map Prod.fst (LastD193.chunks[22]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[23]'(by decide))).drop 0).take 6)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 21 (by decide)) 51 205) (segment_stop _ (row_stop 22 (by decide)) 0 256)) (segment_stop _ (row_stop 23 (by decide)) 0 6)) t hm
  · exact hr

theorem window3663599 (t : ℕ) (hl : 3663599 ≤ t) (hu : t < 3963599) : stopped t := by
  rcases Block3663599.window_reduction t hl hu with hm | hr
  · exact check_kept Block3663599.kept ((((List.map Prod.fst (LastD193.chunks[23]'(by decide))).drop 6).take 250) ++ (((List.map Prod.fst (LastD193.chunks[24]'(by decide))).drop 0).take 212)) (by decide +kernel)
      (merge_stop _ _ (segment_stop _ (row_stop 23 (by decide)) 6 250) (segment_stop _ (row_stop 24 (by decide)) 0 212)) t hm
  · exact hr

theorem window3963599 (t : ℕ) (hl : 3963599 ≤ t) (hu : t < 4263599) : stopped t := by
  rcases Block3963599.window_reduction t hl hu with hm | hr
  · exact check_kept Block3963599.kept ((((List.map Prod.fst (LastD193.chunks[24]'(by decide))).drop 212).take 44) ++ (((List.map Prod.fst (LastD193.chunks[25]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[26]'(by decide))).drop 0).take 197)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 24 (by decide)) 212 44) (segment_stop _ (row_stop 25 (by decide)) 0 256)) (segment_stop _ (row_stop 26 (by decide)) 0 197)) t hm
  · exact hr

theorem region16 (t : ℕ) (hl : 3063599 ≤ t) (hu : t < 4263599) : stopped t := by
  by_cases h3063599 : t < 3363599
  · exact window3063599 t (by omega) h3063599
  by_cases h3363599 : t < 3663599
  · exact window3363599 t (by omega) h3363599
  by_cases h3663599 : t < 3963599
  · exact window3663599 t (by omega) h3663599
  exact window3963599 t (by omega) hu

end D193
