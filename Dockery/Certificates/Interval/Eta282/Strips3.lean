/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta282.Checker

/-!
# Certificate for Lemma 3.3.3 (`η = 0.282`), part 3: strips 68–101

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

/-- Strip 68. -/
theorem strip_68 : strip 27011316 28185722 64 = true := by decide +kernel

/-- Strip 69. -/
theorem strip_69 : strip 28185722 29360127 64 = true := by decide +kernel

/-- Strip 70. -/
theorem strip_70 : strip 29360127 29947329 32 = true := by decide +kernel

/-- Strip 71. -/
theorem strip_71 : strip 29947329 30534532 32 = true := by decide +kernel

/-- Strip 72. -/
theorem strip_72 : strip 30534532 31121734 32 = true := by decide +kernel

/-- Strip 73. -/
theorem strip_73 : strip 31121734 31708937 32 = true := by decide +kernel

/-- Strip 74. -/
theorem strip_74 : strip 31708937 32296139 32 = true := by decide +kernel

/-- Strip 75. -/
theorem strip_75 : strip 32296139 32883342 32 = true := by decide +kernel

/-- Strip 76. -/
theorem strip_76 : strip 32883342 33470544 32 = true := by decide +kernel

/-- Strip 77. -/
theorem strip_77 : strip 33470544 34057747 32 = true := by decide +kernel

/-- Strip 78. -/
theorem strip_78 : strip 34057747 34644949 32 = true := by decide +kernel

/-- Strip 79. -/
theorem strip_79 : strip 34644949 35232152 32 = true := by decide +kernel

/-- Strip 80. -/
theorem strip_80 : strip 35232152 35819354 32 = true := by decide +kernel

/-- Strip 81. -/
theorem strip_81 : strip 35819354 36406557 32 = true := by decide +kernel

/-- Strip 82. -/
theorem strip_82 : strip 36406557 36993760 32 = true := by decide +kernel

/-- Strip 83. -/
theorem strip_83 : strip 36993760 37580963 32 = true := by decide +kernel

/-- Strip 84. -/
theorem strip_84 : strip 37580963 38168165 32 = true := by decide +kernel

/-- Strip 85. -/
theorem strip_85 : strip 38168165 38755368 32 = true := by decide +kernel

/-- Strip 86. -/
theorem strip_86 : strip 38755368 39342570 32 = true := by decide +kernel

/-- Strip 87. -/
theorem strip_87 : strip 39342570 39929773 32 = true := by decide +kernel

/-- Strip 88. -/
theorem strip_88 : strip 39929773 40516975 32 = true := by decide +kernel

/-- Strip 89. -/
theorem strip_89 : strip 40516975 41104178 32 = true := by decide +kernel

/-- Strip 90. -/
theorem strip_90 : strip 41104178 42278583 32 = true := by decide +kernel

/-- Strip 91. -/
theorem strip_91 : strip 42278583 43452988 32 = true := by decide +kernel

/-- Strip 92. -/
theorem strip_92 : strip 43452988 44627393 32 = true := by decide +kernel

/-- Strip 93. -/
theorem strip_93 : strip 44627393 45801798 32 = true := by decide +kernel

/-- Strip 94. -/
theorem strip_94 : strip 45801798 46976204 32 = true := by decide +kernel

/-- Strip 95. -/
theorem strip_95 : strip 46976204 48150609 32 = true := by decide +kernel

/-- Strip 96. -/
theorem strip_96 : strip 48150609 49325014 32 = true := by decide +kernel

/-- Strip 97. -/
theorem strip_97 : strip 49325014 50499419 32 = true := by decide +kernel

/-- Strip 98. -/
theorem strip_98 : strip 50499419 51673824 32 = true := by decide +kernel

/-- Strip 99. -/
theorem strip_99 : strip 51673824 52848229 32 = true := by decide +kernel

/-- Strip 100. -/
theorem strip_100 : strip 52848229 54022634 32 = true := by decide +kernel

/-- Strip 101. -/
theorem strip_101 : strip 54022634 55197039 32 = true := by decide +kernel

/-- Strips 68–101 of the certificate grid. -/
def grid3 : List (ℕ × ℕ × ℕ) := [
  (27011316, 28185722, 64), (28185722, 29360127, 64), (29360127, 29947329, 32),
  (29947329, 30534532, 32), (30534532, 31121734, 32), (31121734, 31708937, 32),
  (31708937, 32296139, 32), (32296139, 32883342, 32), (32883342, 33470544, 32),
  (33470544, 34057747, 32), (34057747, 34644949, 32), (34644949, 35232152, 32),
  (35232152, 35819354, 32), (35819354, 36406557, 32), (36406557, 36993760, 32),
  (36993760, 37580963, 32), (37580963, 38168165, 32), (38168165, 38755368, 32),
  (38755368, 39342570, 32), (39342570, 39929773, 32), (39929773, 40516975, 32),
  (40516975, 41104178, 32), (41104178, 42278583, 32), (42278583, 43452988, 32),
  (43452988, 44627393, 32), (44627393, 45801798, 32), (45801798, 46976204, 32),
  (46976204, 48150609, 32), (48150609, 49325014, 32), (49325014, 50499419, 32),
  (50499419, 51673824, 32), (51673824, 52848229, 32), (52848229, 54022634, 32),
  (54022634, 55197039, 32)]

theorem all_grid3 : ∀ c ∈ grid3, strip c.1 c.2.1 c.2.2 = true := by
  intro c hc
  simp only [grid3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  exacts [strip_68, strip_69, strip_70, strip_71, strip_72, strip_73, strip_74, strip_75, strip_76,
    strip_77, strip_78, strip_79, strip_80, strip_81, strip_82, strip_83, strip_84, strip_85,
    strip_86, strip_87, strip_88, strip_89, strip_90, strip_91, strip_92, strip_93, strip_94,
    strip_95, strip_96, strip_97, strip_98, strip_99, strip_100, strip_101]

end Dockery.Internal.P9K2
