import Glue
import Block5463599
import Block5763599
import Block6063599
import Block6363599

namespace D193
theorem window5463599 (t : ℕ) (hl : 5463599 ≤ t) (hu : t < 5763599) : stopped t := by
  rcases Block5463599.window_reduction t hl hu with hm | hr
  · exact check_kept Block5463599.kept ((((List.map Prod.fst (LastD193.chunks[33]'(by decide))).drop 241).take 15) ++ (((List.map Prod.fst (LastD193.chunks[34]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[35]'(by decide))).drop 0).take 176)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 33 (by decide)) 241 15) (segment_stop _ (row_stop 34 (by decide)) 0 256)) (segment_stop _ (row_stop 35 (by decide)) 0 176)) t hm
  · exact hr

theorem window5763599 (t : ℕ) (hl : 5763599 ≤ t) (hu : t < 6063599) : stopped t := by
  rcases Block5763599.window_reduction t hl hu with hm | hr
  · exact check_kept Block5763599.kept ((((List.map Prod.fst (LastD193.chunks[35]'(by decide))).drop 176).take 80) ++ (((List.map Prod.fst (LastD193.chunks[36]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[37]'(by decide))).drop 0).take 156)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 35 (by decide)) 176 80) (segment_stop _ (row_stop 36 (by decide)) 0 256)) (segment_stop _ (row_stop 37 (by decide)) 0 156)) t hm
  · exact hr

theorem window6063599 (t : ℕ) (hl : 6063599 ≤ t) (hu : t < 6363599) : stopped t := by
  rcases Block6063599.window_reduction t hl hu with hm | hr
  · exact check_kept Block6063599.kept ((((List.map Prod.fst (LastD193.chunks[37]'(by decide))).drop 156).take 100) ++ (((List.map Prod.fst (LastD193.chunks[38]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[39]'(by decide))).drop 0).take 121)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 37 (by decide)) 156 100) (segment_stop _ (row_stop 38 (by decide)) 0 256)) (segment_stop _ (row_stop 39 (by decide)) 0 121)) t hm
  · exact hr

theorem window6363599 (t : ℕ) (hl : 6363599 ≤ t) (hu : t < 6663599) : stopped t := by
  rcases Block6363599.window_reduction t hl hu with hm | hr
  · exact check_kept Block6363599.kept ((((List.map Prod.fst (LastD193.chunks[39]'(by decide))).drop 121).take 135) ++ (((List.map Prod.fst (LastD193.chunks[40]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[41]'(by decide))).drop 0).take 99)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 39 (by decide)) 121 135) (segment_stop _ (row_stop 40 (by decide)) 0 256)) (segment_stop _ (row_stop 41 (by decide)) 0 99)) t hm
  · exact hr

theorem region24 (t : ℕ) (hl : 5463599 ≤ t) (hu : t < 6663599) : stopped t := by
  by_cases h5463599 : t < 5763599
  · exact window5463599 t (by omega) h5463599
  by_cases h5763599 : t < 6063599
  · exact window5763599 t (by omega) h5763599
  by_cases h6063599 : t < 6363599
  · exact window6063599 t (by omega) h6063599
  exact window6363599 t (by omega) hu

end D193
