import Glue
import Block9063599
import Block9363599
import Block9663599
import Block9963599

namespace D193
theorem window9063599 (t : ℕ) (hl : 9063599 ≤ t) (hu : t < 9363599) : stopped t := by
  rcases Block9063599.window_reduction t hl hu with hm | hr
  · exact check_kept Block9063599.kept ((((List.map Prod.fst (LastD193.chunks[56]'(by decide))).drop 57).take 199) ++ (((List.map Prod.fst (LastD193.chunks[57]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[58]'(by decide))).drop 0).take 28)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 56 (by decide)) 57 199) (segment_stop _ (row_stop 57 (by decide)) 0 256)) (segment_stop _ (row_stop 58 (by decide)) 0 28)) t hm
  · exact hr

theorem window9363599 (t : ℕ) (hl : 9363599 ≤ t) (hu : t < 9663599) : stopped t := by
  rcases Block9363599.window_reduction t hl hu with hm | hr
  · exact check_kept Block9363599.kept ((((List.map Prod.fst (LastD193.chunks[58]'(by decide))).drop 28).take 228) ++ (((List.map Prod.fst (LastD193.chunks[59]'(by decide))).drop 0).take 230)) (by decide +kernel)
      (merge_stop _ _ (segment_stop _ (row_stop 58 (by decide)) 28 228) (segment_stop _ (row_stop 59 (by decide)) 0 230)) t hm
  · exact hr

theorem window9663599 (t : ℕ) (hl : 9663599 ≤ t) (hu : t < 9963599) : stopped t := by
  rcases Block9663599.window_reduction t hl hu with hm | hr
  · exact check_kept Block9663599.kept ((((List.map Prod.fst (LastD193.chunks[59]'(by decide))).drop 230).take 26) ++ (((List.map Prod.fst (LastD193.chunks[60]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[61]'(by decide))).drop 0).take 205)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 59 (by decide)) 230 26) (segment_stop _ (row_stop 60 (by decide)) 0 256)) (segment_stop _ (row_stop 61 (by decide)) 0 205)) t hm
  · exact hr

theorem window9963599 (t : ℕ) (hl : 9963599 ≤ t) (hu : t < 10263599) : stopped t := by
  rcases Block9963599.window_reduction t hl hu with hm | hr
  · exact check_kept Block9963599.kept ((((List.map Prod.fst (LastD193.chunks[61]'(by decide))).drop 205).take 51) ++ (((List.map Prod.fst (LastD193.chunks[62]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[63]'(by decide))).drop 0).take 145)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 61 (by decide)) 205 51) (segment_stop _ (row_stop 62 (by decide)) 0 256)) (segment_stop _ (row_stop 63 (by decide)) 0 145)) t hm
  · exact hr

theorem region36 (t : ℕ) (hl : 9063599 ≤ t) (hu : t < 10263599) : stopped t := by
  by_cases h9063599 : t < 9363599
  · exact window9063599 t (by omega) h9063599
  by_cases h9363599 : t < 9663599
  · exact window9363599 t (by omega) h9363599
  by_cases h9663599 : t < 9963599
  · exact window9663599 t (by omega) h9663599
  exact window9963599 t (by omega) hu

end D193
