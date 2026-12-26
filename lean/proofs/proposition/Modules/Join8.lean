import Glue
import Block663599
import Block963599
import Block1263599
import Block1563599

namespace D193
theorem window663599 (t : ℕ) (hl : 663599 ≤ t) (hu : t < 963599) : stopped t := by
  rcases Block663599.window_reduction t hl hu with hm | hr
  · exact check_kept Block663599.kept ((((List.map Prod.fst (LastD193.chunks[4]'(by decide))).drop 49).take 207) ++ (((List.map Prod.fst (LastD193.chunks[5]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[6]'(by decide))).drop 0).take 16)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 4 (by decide)) 49 207) (segment_stop _ (row_stop 5 (by decide)) 0 256)) (segment_stop _ (row_stop 6 (by decide)) 0 16)) t hm
  · exact hr

theorem window963599 (t : ℕ) (hl : 963599 ≤ t) (hu : t < 1263599) : stopped t := by
  rcases Block963599.window_reduction t hl hu with hm | hr
  · exact check_kept Block963599.kept ((((List.map Prod.fst (LastD193.chunks[6]'(by decide))).drop 16).take 240) ++ (((List.map Prod.fst (LastD193.chunks[7]'(by decide))).drop 0).take 256)) (by decide +kernel)
      (merge_stop _ _ (segment_stop _ (row_stop 6 (by decide)) 16 240) (segment_stop _ (row_stop 7 (by decide)) 0 256)) t hm
  · exact hr

theorem window1263599 (t : ℕ) (hl : 1263599 ≤ t) (hu : t < 1563599) : stopped t := by
  rcases Block1263599.window_reduction t hl hu with hm | hr
  · exact check_kept Block1263599.kept ((((List.map Prod.fst (LastD193.chunks[8]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[9]'(by decide))).drop 0).take 238)) (by decide +kernel)
      (merge_stop _ _ (segment_stop _ (row_stop 8 (by decide)) 0 256) (segment_stop _ (row_stop 9 (by decide)) 0 238)) t hm
  · exact hr

theorem window1563599 (t : ℕ) (hl : 1563599 ≤ t) (hu : t < 1863599) : stopped t := by
  rcases Block1563599.window_reduction t hl hu with hm | hr
  · exact check_kept Block1563599.kept ((((List.map Prod.fst (LastD193.chunks[9]'(by decide))).drop 238).take 18) ++ (((List.map Prod.fst (LastD193.chunks[10]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[11]'(by decide))).drop 0).take 242)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 9 (by decide)) 238 18) (segment_stop _ (row_stop 10 (by decide)) 0 256)) (segment_stop _ (row_stop 11 (by decide)) 0 242)) t hm
  · exact hr

theorem region8 (t : ℕ) (hl : 663599 ≤ t) (hu : t < 1863599) : stopped t := by
  by_cases h663599 : t < 963599
  · exact window663599 t (by omega) h663599
  by_cases h963599 : t < 1263599
  · exact window963599 t (by omega) h963599
  by_cases h1263599 : t < 1563599
  · exact window1263599 t (by omega) h1263599
  exact window1563599 t (by omega) hu

end D193
