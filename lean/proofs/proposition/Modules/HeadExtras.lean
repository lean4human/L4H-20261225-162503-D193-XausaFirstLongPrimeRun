import LastBasis
namespace LastD193
def headRows0 : List (ℕ × ℕ) := [
  (4, 1), (6, 2), (7, 0), (9, 3), (11, 1), (13, 1), (14, 1), (16, 0),
  (18, 0), (20, 0), (21, 1), (23, 2), (25, 1), (27, 1), (28, 2), (30, 1),
  (32, 3), (34, 1), (35, 0), (37, 1), (39, 1), (41, 2), (42, 1), (44, 0),
  (46, 0), (48, 1), (49, 1), (51, 2), (53, 0), (55, 1), (56, 0), (58, 1),
  (60, 0), (62, 3), (63, 1), (65, 0), (67, 2), (105, 2), (209, 2), (266, 1),
  (273, 0), (279, 1), (702, 1), (881, 2), (961, 1), (987, 2), (1050, 1), (1185, 1),
  (1948, 4), (2405, 1), (2534, 2), (3919, 2), (4228, 3), (5833, 2), (5957, 2), (6771, 2),
  (6902, 0), (7238, 2), (7770, 1), (7819, 1), (8542, 1), (8644, 2), (9708, 0)]
theorem headChecked0 : headRows0.all valid = true := by decide +kernel
def headTables : List (List (ℕ × ℕ)) := [headRows0]
def headExtras : List ℕ := headTables.flatMap (List.map Prod.fst)

theorem headExtras_verified : ∀ t ∈ headExtras, ∃ k ≤ 4, karttunenRun (3*t+1) k := by
  intro t ht
  obtain ⟨l, hl, ht⟩ := List.mem_flatMap.mp ht
  have hAll : headTables.all (fun r => r.all valid) = true := by
    simp only [headTables, List.all_cons, Bool.and_eq_true, List.all_nil, and_true]
    exact headChecked0
  exact run_of_list ((List.all_eq_true.mp hAll) l hl) ht

end LastD193
