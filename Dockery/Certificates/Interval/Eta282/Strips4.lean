/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta282.Checker

/-!
# Certificate for Lemma 3.3.3 (`η = 0.282`), part 4: strips 102–135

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

/-- Strip 102. -/
theorem strip_102 : strip 55197039 56371445 32 = true := by decide +kernel

/-- Strip 103. -/
theorem strip_103 : strip 56371445 57545850 32 = true := by decide +kernel

/-- Strip 104. -/
theorem strip_104 : strip 57545850 58720255 32 = true := by decide +kernel

/-- Strip 105. -/
theorem strip_105 : strip 58720255 61069065 32 = true := by decide +kernel

/-- Strip 106. -/
theorem strip_106 : strip 61069065 63417875 32 = true := by decide +kernel

/-- Strip 107. -/
theorem strip_107 : strip 63417875 65766686 32 = true := by decide +kernel

/-- Strip 108. -/
theorem strip_108 : strip 65766686 68115496 32 = true := by decide +kernel

/-- Strip 109. -/
theorem strip_109 : strip 68115496 70464306 32 = true := by decide +kernel

/-- Strip 110. -/
theorem strip_110 : strip 70464306 72813116 32 = true := by decide +kernel

/-- Strip 111. -/
theorem strip_111 : strip 72813116 75161927 32 = true := by decide +kernel

/-- Strip 112. -/
theorem strip_112 : strip 75161927 77510737 32 = true := by decide +kernel

/-- Strip 113. -/
theorem strip_113 : strip 77510737 79859547 32 = true := by decide +kernel

/-- Strip 114. -/
theorem strip_114 : strip 79859547 81033952 16 = true := by decide +kernel

/-- Strip 115. -/
theorem strip_115 : strip 81033952 82208357 16 = true := by decide +kernel

/-- Strip 116. -/
theorem strip_116 : strip 82208357 83382762 16 = true := by decide +kernel

/-- Strip 117. -/
theorem strip_117 : strip 83382762 84557168 16 = true := by decide +kernel

/-- Strip 118. -/
theorem strip_118 : strip 84557168 85731573 16 = true := by decide +kernel

/-- Strip 119. -/
theorem strip_119 : strip 85731573 86905978 16 = true := by decide +kernel

/-- Strip 120. -/
theorem strip_120 : strip 86905978 88080383 16 = true := by decide +kernel

/-- Strip 121. -/
theorem strip_121 : strip 88080383 89254788 16 = true := by decide +kernel

/-- Strip 122. -/
theorem strip_122 : strip 89254788 93952409 32 = true := by decide +kernel

/-- Strip 123. -/
theorem strip_123 : strip 93952409 98650029 32 = true := by decide +kernel

/-- Strip 124. -/
theorem strip_124 : strip 98650029 100998839 16 = true := by decide +kernel

/-- Strip 125. -/
theorem strip_125 : strip 100998839 103347650 16 = true := by decide +kernel

/-- Strip 126. -/
theorem strip_126 : strip 103347650 105696460 16 = true := by decide +kernel

/-- Strip 127. -/
theorem strip_127 : strip 105696460 108045270 16 = true := by decide +kernel

/-- Strip 128. -/
theorem strip_128 : strip 108045270 110394080 16 = true := by decide +kernel

/-- Strip 129. -/
theorem strip_129 : strip 110394080 112742891 16 = true := by decide +kernel

/-- Strip 130. -/
theorem strip_130 : strip 112742891 115091701 16 = true := by decide +kernel

/-- Strip 131. -/
theorem strip_131 : strip 115091701 117440511 16 = true := by decide +kernel

/-- Strip 132. -/
theorem strip_132 : strip 117440511 119789321 16 = true := by decide +kernel

/-- Strip 133. -/
theorem strip_133 : strip 119789321 122138132 16 = true := by decide +kernel

/-- Strip 134. -/
theorem strip_134 : strip 122138132 124486942 16 = true := by decide +kernel

/-- Strip 135. -/
theorem strip_135 : strip 124486942 126835752 16 = true := by decide +kernel

/-- Strips 102–135 of the certificate grid. -/
def grid4 : List (ℕ × ℕ × ℕ) := [
  (55197039, 56371445, 32), (56371445, 57545850, 32), (57545850, 58720255, 32),
  (58720255, 61069065, 32), (61069065, 63417875, 32), (63417875, 65766686, 32),
  (65766686, 68115496, 32), (68115496, 70464306, 32), (70464306, 72813116, 32),
  (72813116, 75161927, 32), (75161927, 77510737, 32), (77510737, 79859547, 32),
  (79859547, 81033952, 16), (81033952, 82208357, 16), (82208357, 83382762, 16),
  (83382762, 84557168, 16), (84557168, 85731573, 16), (85731573, 86905978, 16),
  (86905978, 88080383, 16), (88080383, 89254788, 16), (89254788, 93952409, 32),
  (93952409, 98650029, 32), (98650029, 100998839, 16), (100998839, 103347650, 16),
  (103347650, 105696460, 16), (105696460, 108045270, 16), (108045270, 110394080, 16),
  (110394080, 112742891, 16), (112742891, 115091701, 16), (115091701, 117440511, 16),
  (117440511, 119789321, 16), (119789321, 122138132, 16), (122138132, 124486942, 16),
  (124486942, 126835752, 16)]

theorem all_grid4 : ∀ c ∈ grid4, strip c.1 c.2.1 c.2.2 = true := by
  intro c hc
  simp only [grid4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  exacts [strip_102, strip_103, strip_104, strip_105, strip_106, strip_107, strip_108, strip_109,
    strip_110, strip_111, strip_112, strip_113, strip_114, strip_115, strip_116, strip_117,
    strip_118, strip_119, strip_120, strip_121, strip_122, strip_123, strip_124, strip_125,
    strip_126, strip_127, strip_128, strip_129, strip_130, strip_131, strip_132, strip_133,
    strip_134, strip_135]

end Dockery.Internal.P9K2
