/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta282.Checker

/-!
# Certificate for Lemma 3.3.3 (`η = 0.282`), part 2: strips 34–67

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

/-- Strip 34. -/
theorem strip_34 : strip 13505657 13799258 32 = true := by decide +kernel

/-- Strip 35. -/
theorem strip_35 : strip 13799258 14092860 32 = true := by decide +kernel

/-- Strip 36. -/
theorem strip_36 : strip 14092860 14386461 32 = true := by decide +kernel

/-- Strip 37. -/
theorem strip_37 : strip 14386461 14680062 32 = true := by decide +kernel

/-- Strip 38. -/
theorem strip_38 : strip 14680062 14973663 32 = true := by decide +kernel

/-- Strip 39. -/
theorem strip_39 : strip 14973663 15267265 32 = true := by decide +kernel

/-- Strip 40. -/
theorem strip_40 : strip 15267265 15560866 32 = true := by decide +kernel

/-- Strip 41. -/
theorem strip_41 : strip 15560866 15854467 32 = true := by decide +kernel

/-- Strip 42. -/
theorem strip_42 : strip 15854467 16148068 32 = true := by decide +kernel

/-- Strip 43. -/
theorem strip_43 : strip 16148068 16441670 32 = true := by decide +kernel

/-- Strip 44. -/
theorem strip_44 : strip 16441670 16735271 32 = true := by decide +kernel

/-- Strip 45. -/
theorem strip_45 : strip 16735271 17028872 32 = true := by decide +kernel

/-- Strip 46. -/
theorem strip_46 : strip 17028872 17322473 32 = true := by decide +kernel

/-- Strip 47. -/
theorem strip_47 : strip 17322473 17616075 32 = true := by decide +kernel

/-- Strip 48. -/
theorem strip_48 : strip 17616075 17909676 32 = true := by decide +kernel

/-- Strip 49. -/
theorem strip_49 : strip 17909676 18203278 32 = true := by decide +kernel

/-- Strip 50. -/
theorem strip_50 : strip 18203278 18496879 32 = true := by decide +kernel

/-- Strip 51. -/
theorem strip_51 : strip 18496879 18790481 32 = true := by decide +kernel

/-- Strip 52. -/
theorem strip_52 : strip 18790481 19084082 32 = true := by decide +kernel

/-- Strip 53. -/
theorem strip_53 : strip 19084082 19377683 32 = true := by decide +kernel

/-- Strip 54. -/
theorem strip_54 : strip 19377683 19671284 32 = true := by decide +kernel

/-- Strip 55. -/
theorem strip_55 : strip 19671284 19964886 32 = true := by decide +kernel

/-- Strip 56. -/
theorem strip_56 : strip 19964886 20258487 32 = true := by decide +kernel

/-- Strip 57. -/
theorem strip_57 : strip 20258487 20552088 32 = true := by decide +kernel

/-- Strip 58. -/
theorem strip_58 : strip 20552088 20845689 32 = true := by decide +kernel

/-- Strip 59. -/
theorem strip_59 : strip 20845689 21139291 32 = true := by decide +kernel

/-- Strip 60. -/
theorem strip_60 : strip 21139291 21432892 32 = true := by decide +kernel

/-- Strip 61. -/
theorem strip_61 : strip 21432892 21726493 32 = true := by decide +kernel

/-- Strip 62. -/
theorem strip_62 : strip 21726493 22020094 32 = true := by decide +kernel

/-- Strip 63. -/
theorem strip_63 : strip 22020094 22313696 32 = true := by decide +kernel

/-- Strip 64. -/
theorem strip_64 : strip 22313696 23488101 64 = true := by decide +kernel

/-- Strip 65. -/
theorem strip_65 : strip 23488101 24662506 64 = true := by decide +kernel

/-- Strip 66. -/
theorem strip_66 : strip 24662506 25836911 64 = true := by decide +kernel

/-- Strip 67. -/
theorem strip_67 : strip 25836911 27011316 64 = true := by decide +kernel

/-- Strips 34–67 of the certificate grid. -/
def grid2 : List (ℕ × ℕ × ℕ) := [
  (13505657, 13799258, 32), (13799258, 14092860, 32), (14092860, 14386461, 32),
  (14386461, 14680062, 32), (14680062, 14973663, 32), (14973663, 15267265, 32),
  (15267265, 15560866, 32), (15560866, 15854467, 32), (15854467, 16148068, 32),
  (16148068, 16441670, 32), (16441670, 16735271, 32), (16735271, 17028872, 32),
  (17028872, 17322473, 32), (17322473, 17616075, 32), (17616075, 17909676, 32),
  (17909676, 18203278, 32), (18203278, 18496879, 32), (18496879, 18790481, 32),
  (18790481, 19084082, 32), (19084082, 19377683, 32), (19377683, 19671284, 32),
  (19671284, 19964886, 32), (19964886, 20258487, 32), (20258487, 20552088, 32),
  (20552088, 20845689, 32), (20845689, 21139291, 32), (21139291, 21432892, 32),
  (21432892, 21726493, 32), (21726493, 22020094, 32), (22020094, 22313696, 32),
  (22313696, 23488101, 64), (23488101, 24662506, 64), (24662506, 25836911, 64),
  (25836911, 27011316, 64)]

theorem all_grid2 : ∀ c ∈ grid2, strip c.1 c.2.1 c.2.2 = true := by
  intro c hc
  simp only [grid2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  exacts [strip_34, strip_35, strip_36, strip_37, strip_38, strip_39, strip_40, strip_41, strip_42,
    strip_43, strip_44, strip_45, strip_46, strip_47, strip_48, strip_49, strip_50, strip_51,
    strip_52, strip_53, strip_54, strip_55, strip_56, strip_57, strip_58, strip_59, strip_60,
    strip_61, strip_62, strip_63, strip_64, strip_65, strip_66, strip_67]

end Dockery.Internal.P9K2
