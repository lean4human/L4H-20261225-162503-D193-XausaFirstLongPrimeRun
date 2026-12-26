import Glue
import Block6663599
import Block6963599
import Block7263599
import Block7563599

namespace D193
theorem window6663599 (t : ℕ) (hl : 6663599 ≤ t) (hu : t < 6963599) : stopped t := by
  rcases Block6663599.window_reduction t hl hu with hm | hr
  · exact check_kept Block6663599.kept ((((List.map Prod.fst (LastD193.chunks[41]'(by decide))).drop 99).take 157) ++ (((List.map Prod.fst (LastD193.chunks[42]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[43]'(by decide))).drop 0).take 70)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 41 (by decide)) 99 157) (segment_stop _ (row_stop 42 (by decide)) 0 256)) (segment_stop _ (row_stop 43 (by decide)) 0 70)) t hm
  · exact hr

theorem window6963599 (t : ℕ) (hl : 6963599 ≤ t) (hu : t < 7263599) : stopped t := by
  rcases Block6963599.window_reduction t hl hu with hm | hr
  · exact check_kept Block6963599.kept ((((List.map Prod.fst (LastD193.chunks[43]'(by decide))).drop 70).take 186) ++ (((List.map Prod.fst (LastD193.chunks[44]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[45]'(by decide))).drop 0).take 8)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 43 (by decide)) 70 186) (segment_stop _ (row_stop 44 (by decide)) 0 256)) (segment_stop _ (row_stop 45 (by decide)) 0 8)) t hm
  · exact hr

theorem window7263599 (t : ℕ) (hl : 7263599 ≤ t) (hu : t < 7563599) : stopped t := by
  rcases Block7263599.window_reduction t hl hu with hm | hr
  · exact check_kept Block7263599.kept ((((List.map Prod.fst (LastD193.chunks[45]'(by decide))).drop 8).take 248) ++ (((List.map Prod.fst (LastD193.chunks[46]'(by decide))).drop 0).take 239)) (by decide +kernel)
      (merge_stop _ _ (segment_stop _ (row_stop 45 (by decide)) 8 248) (segment_stop _ (row_stop 46 (by decide)) 0 239)) t hm
  · exact hr

theorem window7563599 (t : ℕ) (hl : 7563599 ≤ t) (hu : t < 7863599) : stopped t := by
  rcases Block7563599.window_reduction t hl hu with hm | hr
  · exact check_kept Block7563599.kept ((((List.map Prod.fst (LastD193.chunks[46]'(by decide))).drop 239).take 17) ++ (((List.map Prod.fst (LastD193.chunks[47]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[48]'(by decide))).drop 0).take 212)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 46 (by decide)) 239 17) (segment_stop _ (row_stop 47 (by decide)) 0 256)) (segment_stop _ (row_stop 48 (by decide)) 0 212)) t hm
  · exact hr

theorem region28 (t : ℕ) (hl : 6663599 ≤ t) (hu : t < 7863599) : stopped t := by
  by_cases h6663599 : t < 6963599
  · exact window6663599 t (by omega) h6663599
  by_cases h6963599 : t < 7263599
  · exact window6963599 t (by omega) h6963599
  by_cases h7263599 : t < 7563599
  · exact window7263599 t (by omega) h7263599
  exact window7563599 t (by omega) hu

end D193
