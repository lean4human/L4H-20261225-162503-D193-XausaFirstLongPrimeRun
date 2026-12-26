import Glue
import Block10263599
import Block10563599
import Block10863599
import Block11163599

namespace D193
theorem window10263599 (t : ℕ) (hl : 10263599 ≤ t) (hu : t < 10563599) : stopped t := by
  rcases Block10263599.window_reduction t hl hu with hm | hr
  · exact check_kept Block10263599.kept ((((List.map Prod.fst (LastD193.chunks[63]'(by decide))).drop 145).take 111) ++ (((List.map Prod.fst (LastD193.chunks[64]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[65]'(by decide))).drop 0).take 103)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 63 (by decide)) 145 111) (segment_stop _ (row_stop 64 (by decide)) 0 256)) (segment_stop _ (row_stop 65 (by decide)) 0 103)) t hm
  · exact hr

theorem window10563599 (t : ℕ) (hl : 10563599 ≤ t) (hu : t < 10863599) : stopped t := by
  rcases Block10563599.window_reduction t hl hu with hm | hr
  · exact check_kept Block10563599.kept ((((List.map Prod.fst (LastD193.chunks[65]'(by decide))).drop 103).take 153) ++ (((List.map Prod.fst (LastD193.chunks[66]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[67]'(by decide))).drop 0).take 64)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 65 (by decide)) 103 153) (segment_stop _ (row_stop 66 (by decide)) 0 256)) (segment_stop _ (row_stop 67 (by decide)) 0 64)) t hm
  · exact hr

theorem window10863599 (t : ℕ) (hl : 10863599 ≤ t) (hu : t < 11163599) : stopped t := by
  rcases Block10863599.window_reduction t hl hu with hm | hr
  · exact check_kept Block10863599.kept ((((List.map Prod.fst (LastD193.chunks[67]'(by decide))).drop 64).take 192) ++ (((List.map Prod.fst (LastD193.chunks[68]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[69]'(by decide))).drop 0).take 41)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 67 (by decide)) 64 192) (segment_stop _ (row_stop 68 (by decide)) 0 256)) (segment_stop _ (row_stop 69 (by decide)) 0 41)) t hm
  · exact hr

theorem window11163599 (t : ℕ) (hl : 11163599 ≤ t) (hu : t < 11463599) : stopped t := by
  rcases Block11163599.window_reduction t hl hu with hm | hr
  · exact check_kept Block11163599.kept ((((List.map Prod.fst (LastD193.chunks[69]'(by decide))).drop 41).take 215) ++ (((List.map Prod.fst (LastD193.chunks[70]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[71]'(by decide))).drop 0).take 5)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 69 (by decide)) 41 215) (segment_stop _ (row_stop 70 (by decide)) 0 256)) (segment_stop _ (row_stop 71 (by decide)) 0 5)) t hm
  · exact hr

theorem region40 (t : ℕ) (hl : 10263599 ≤ t) (hu : t < 11463599) : stopped t := by
  by_cases h10263599 : t < 10563599
  · exact window10263599 t (by omega) h10263599
  by_cases h10563599 : t < 10863599
  · exact window10563599 t (by omega) h10563599
  by_cases h10863599 : t < 11163599
  · exact window10863599 t (by omega) h10863599
  exact window11163599 t (by omega) hu

end D193
