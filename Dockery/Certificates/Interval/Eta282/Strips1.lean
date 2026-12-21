/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta282.Checker

/-!
# Certificate for Lemma 3.3.3 (`η = 0.282`), part 1: strips 0–33

Each theorem is `strip w0 w1 n = true` for one strip of the grid in
`Dockery.Certificates.Interval.Eta282.Certificate`, checked by kernel evaluation (`decide +kernel`).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, version of 21 December 2026, Lemma 3.3.3 and
  Appendix B.
-/

@[expose] public section

namespace Dockery.Internal.P9K2

/-- Strip 0. -/
theorem strip_0 : strip 0 1174405 64 = true := by decide +kernel

/-- Strip 1. -/
theorem strip_1 : strip 1174405 2348810 64 = true := by decide +kernel

/-- Strip 2. -/
theorem strip_2 : strip 2348810 3523215 64 = true := by decide +kernel

/-- Strip 3. -/
theorem strip_3 : strip 3523215 4697620 64 = true := by decide +kernel

/-- Strip 4. -/
theorem strip_4 : strip 4697620 4991221 32 = true := by decide +kernel

/-- Strip 5. -/
theorem strip_5 : strip 4991221 5284822 32 = true := by decide +kernel

/-- Strip 6. -/
theorem strip_6 : strip 5284822 5578423 32 = true := by decide +kernel

/-- Strip 7. -/
theorem strip_7 : strip 5578423 5872025 32 = true := by decide +kernel

/-- Strip 8. -/
theorem strip_8 : strip 5872025 6165626 32 = true := by decide +kernel

/-- Strip 9. -/
theorem strip_9 : strip 6165626 6459227 32 = true := by decide +kernel

/-- Strip 10. -/
theorem strip_10 : strip 6459227 6752828 32 = true := by decide +kernel

/-- Strip 11. -/
theorem strip_11 : strip 6752828 7046430 32 = true := by decide +kernel

/-- Strip 12. -/
theorem strip_12 : strip 7046430 7340031 32 = true := by decide +kernel

/-- Strip 13. -/
theorem strip_13 : strip 7340031 7633632 32 = true := by decide +kernel

/-- Strip 14. -/
theorem strip_14 : strip 7633632 7927233 32 = true := by decide +kernel

/-- Strip 15. -/
theorem strip_15 : strip 7927233 8220835 32 = true := by decide +kernel

/-- Strip 16. -/
theorem strip_16 : strip 8220835 8514436 32 = true := by decide +kernel

/-- Strip 17. -/
theorem strip_17 : strip 8514436 8808037 32 = true := by decide +kernel

/-- Strip 18. -/
theorem strip_18 : strip 8808037 9101638 32 = true := by decide +kernel

/-- Strip 19. -/
theorem strip_19 : strip 9101638 9395240 32 = true := by decide +kernel

/-- Strip 20. -/
theorem strip_20 : strip 9395240 9688841 32 = true := by decide +kernel

/-- Strip 21. -/
theorem strip_21 : strip 9688841 9982442 32 = true := by decide +kernel

/-- Strip 22. -/
theorem strip_22 : strip 9982442 10276043 32 = true := by decide +kernel

/-- Strip 23. -/
theorem strip_23 : strip 10276043 10569645 32 = true := by decide +kernel

/-- Strip 24. -/
theorem strip_24 : strip 10569645 10863246 32 = true := by decide +kernel

/-- Strip 25. -/
theorem strip_25 : strip 10863246 11156847 32 = true := by decide +kernel

/-- Strip 26. -/
theorem strip_26 : strip 11156847 11450448 32 = true := by decide +kernel

/-- Strip 27. -/
theorem strip_27 : strip 11450448 11744050 32 = true := by decide +kernel

/-- Strip 28. -/
theorem strip_28 : strip 11744050 12037651 32 = true := by decide +kernel

/-- Strip 29. -/
theorem strip_29 : strip 12037651 12331252 32 = true := by decide +kernel

/-- Strip 30. -/
theorem strip_30 : strip 12331252 12624853 32 = true := by decide +kernel

/-- Strip 31. -/
theorem strip_31 : strip 12624853 12918455 32 = true := by decide +kernel

/-- Strip 32. -/
theorem strip_32 : strip 12918455 13212056 32 = true := by decide +kernel

/-- Strip 33. -/
theorem strip_33 : strip 13212056 13505657 32 = true := by decide +kernel

/-- Strips 0–33 of the certificate grid. -/
def grid1 : List (ℕ × ℕ × ℕ) := [
  (0, 1174405, 64), (1174405, 2348810, 64), (2348810, 3523215, 64), (3523215, 4697620, 64),
  (4697620, 4991221, 32), (4991221, 5284822, 32), (5284822, 5578423, 32), (5578423, 5872025, 32),
  (5872025, 6165626, 32), (6165626, 6459227, 32), (6459227, 6752828, 32), (6752828, 7046430, 32),
  (7046430, 7340031, 32), (7340031, 7633632, 32), (7633632, 7927233, 32), (7927233, 8220835, 32),
  (8220835, 8514436, 32), (8514436, 8808037, 32), (8808037, 9101638, 32), (9101638, 9395240, 32),
  (9395240, 9688841, 32), (9688841, 9982442, 32), (9982442, 10276043, 32), (10276043, 10569645, 32),
  (10569645, 10863246, 32), (10863246, 11156847, 32), (11156847, 11450448, 32),
  (11450448, 11744050, 32), (11744050, 12037651, 32), (12037651, 12331252, 32),
  (12331252, 12624853, 32), (12624853, 12918455, 32), (12918455, 13212056, 32),
  (13212056, 13505657, 32)]

theorem all_grid1 : ∀ c ∈ grid1, strip c.1 c.2.1 c.2.2 = true := by
  intro c hc
  simp only [grid1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  exacts [strip_0, strip_1, strip_2, strip_3, strip_4, strip_5, strip_6, strip_7, strip_8, strip_9,
    strip_10, strip_11, strip_12, strip_13, strip_14, strip_15, strip_16, strip_17, strip_18,
    strip_19, strip_20, strip_21, strip_22, strip_23, strip_24, strip_25, strip_26, strip_27,
    strip_28, strip_29, strip_30, strip_31, strip_32, strip_33]

end Dockery.Internal.P9K2
