import Glue
import Block3334
import Block10000
import Block63599
import Block363599

namespace D193
theorem window3334 (t : ℕ) (hl : 3334 ≤ t) (hu : t < 10000) : stopped t := by
  rcases Block3334.window_reduction t hl hu with hm | hr
  · exact check_kept Block3334.kept ((((LastD193.headExtras).drop 51).take 12)) (by decide +kernel)
      (segment_stop _ LastD193.headExtras_verified 51 12) t hm
  · exact hr

theorem window10000 (t : ℕ) (hl : 10000 ≤ t) (hu : t < 63599) : stopped t := by
  rcases Block10000.window_reduction t hl hu with hm | hr
  · exact check_kept Block10000.kept ((((List.map Prod.fst (LastD193.chunks[0]'(by decide))).drop 19).take 86)) (by decide +kernel)
      (segment_stop _ (row_stop 0 (by decide)) 19 86) t hm
  · exact hr

theorem window63599 (t : ℕ) (hl : 63599 ≤ t) (hu : t < 363599) : stopped t := by
  rcases Block63599.window_reduction t hl hu with hm | hr
  · exact check_kept Block63599.kept ((((List.map Prod.fst (LastD193.chunks[0]'(by decide))).drop 105).take 151) ++ (((List.map Prod.fst (LastD193.chunks[1]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[2]'(by decide))).drop 0).take 74)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 0 (by decide)) 105 151) (segment_stop _ (row_stop 1 (by decide)) 0 256)) (segment_stop _ (row_stop 2 (by decide)) 0 74)) t hm
  · exact hr

theorem window363599 (t : ℕ) (hl : 363599 ≤ t) (hu : t < 663599) : stopped t := by
  rcases Block363599.window_reduction t hl hu with hm | hr
  · exact check_kept Block363599.kept ((((List.map Prod.fst (LastD193.chunks[2]'(by decide))).drop 74).take 182) ++ (((List.map Prod.fst (LastD193.chunks[3]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[4]'(by decide))).drop 0).take 49)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 2 (by decide)) 74 182) (segment_stop _ (row_stop 3 (by decide)) 0 256)) (segment_stop _ (row_stop 4 (by decide)) 0 49)) t hm
  · exact hr

theorem region4 (t : ℕ) (hl : 3334 ≤ t) (hu : t < 663599) : stopped t := by
  by_cases h3334 : t < 10000
  · exact window3334 t (by omega) h3334
  by_cases h10000 : t < 63599
  · exact window10000 t (by omega) h10000
  by_cases h63599 : t < 363599
  · exact window63599 t (by omega) h63599
  exact window363599 t (by omega) hu

end D193
