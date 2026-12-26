import Glue
import Block4263599
import Block4563599
import Block4863599
import Block5163599

namespace D193
theorem window4263599 (t : ℕ) (hl : 4263599 ≤ t) (hu : t < 4563599) : stopped t := by
  rcases Block4263599.window_reduction t hl hu with hm | hr
  · exact check_kept Block4263599.kept ((((List.map Prod.fst (LastD193.chunks[26]'(by decide))).drop 197).take 59) ++ (((List.map Prod.fst (LastD193.chunks[27]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[28]'(by decide))).drop 0).take 138)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 26 (by decide)) 197 59) (segment_stop _ (row_stop 27 (by decide)) 0 256)) (segment_stop _ (row_stop 28 (by decide)) 0 138)) t hm
  · exact hr

theorem window4563599 (t : ℕ) (hl : 4563599 ≤ t) (hu : t < 4863599) : stopped t := by
  rcases Block4563599.window_reduction t hl hu with hm | hr
  · exact check_kept Block4563599.kept ((((List.map Prod.fst (LastD193.chunks[28]'(by decide))).drop 138).take 118) ++ (((List.map Prod.fst (LastD193.chunks[29]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[30]'(by decide))).drop 0).take 103)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 28 (by decide)) 138 118) (segment_stop _ (row_stop 29 (by decide)) 0 256)) (segment_stop _ (row_stop 30 (by decide)) 0 103)) t hm
  · exact hr

theorem window4863599 (t : ℕ) (hl : 4863599 ≤ t) (hu : t < 5163599) : stopped t := by
  rcases Block4863599.window_reduction t hl hu with hm | hr
  · exact check_kept Block4863599.kept ((((List.map Prod.fst (LastD193.chunks[30]'(by decide))).drop 103).take 153) ++ (((List.map Prod.fst (LastD193.chunks[31]'(by decide))).drop 0).take 256) ++ (((List.map Prod.fst (LastD193.chunks[32]'(by decide))).drop 0).take 32)) (by decide +kernel)
      (merge_stop _ _ (merge_stop _ _ (segment_stop _ (row_stop 30 (by decide)) 103 153) (segment_stop _ (row_stop 31 (by decide)) 0 256)) (segment_stop _ (row_stop 32 (by decide)) 0 32)) t hm
  · exact hr

theorem window5163599 (t : ℕ) (hl : 5163599 ≤ t) (hu : t < 5463599) : stopped t := by
  rcases Block5163599.window_reduction t hl hu with hm | hr
  · exact check_kept Block5163599.kept ((((List.map Prod.fst (LastD193.chunks[32]'(by decide))).drop 32).take 224) ++ (((List.map Prod.fst (LastD193.chunks[33]'(by decide))).drop 0).take 241)) (by decide +kernel)
      (merge_stop _ _ (segment_stop _ (row_stop 32 (by decide)) 32 224) (segment_stop _ (row_stop 33 (by decide)) 0 241)) t hm
  · exact hr

theorem region20 (t : ℕ) (hl : 4263599 ≤ t) (hu : t < 5463599) : stopped t := by
  by_cases h4263599 : t < 4563599
  · exact window4263599 t (by omega) h4263599
  by_cases h4563599 : t < 4863599
  · exact window4563599 t (by omega) h4563599
  by_cases h4863599 : t < 5163599
  · exact window4863599 t (by omega) h4863599
  exact window5163599 t (by omega) hu

end D193
