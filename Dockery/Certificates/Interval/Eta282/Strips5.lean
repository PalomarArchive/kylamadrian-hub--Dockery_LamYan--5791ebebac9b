/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta282.Checker

/-!
# Certificate for Lemma 3.3.3 (`η = 0.282`), part 5: strips 136–169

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

/-- Strip 136. -/
theorem strip_136 : strip 126835752 129184562 16 = true := by decide +kernel

/-- Strip 137. -/
theorem strip_137 : strip 129184562 131533373 16 = true := by decide +kernel

/-- Strip 138. -/
theorem strip_138 : strip 131533373 136230993 16 = true := by decide +kernel

/-- Strip 139. -/
theorem strip_139 : strip 136230993 140928614 16 = true := by decide +kernel

/-- Strip 140. -/
theorem strip_140 : strip 140928614 145626234 16 = true := by decide +kernel

/-- Strip 141. -/
theorem strip_141 : strip 145626234 150323855 16 = true := by decide +kernel

/-- Strip 142. -/
theorem strip_142 : strip 150323855 155021475 16 = true := by decide +kernel

/-- Strip 143. -/
theorem strip_143 : strip 155021475 159719096 16 = true := by decide +kernel

/-- Strip 144. -/
theorem strip_144 : strip 159719096 164416716 16 = true := by decide +kernel

/-- Strip 145. -/
theorem strip_145 : strip 164416716 169114337 16 = true := by decide +kernel

/-- Strip 146. -/
theorem strip_146 : strip 169114337 173811957 16 = true := by decide +kernel

/-- Strip 147. -/
theorem strip_147 : strip 173811957 178509578 16 = true := by decide +kernel

/-- Strip 148. -/
theorem strip_148 : strip 178509578 183207198 16 = true := by decide +kernel

/-- Strip 149. -/
theorem strip_149 : strip 183207198 187904819 16 = true := by decide +kernel

/-- Strip 150. -/
theorem strip_150 : strip 187904819 192602439 16 = true := by decide +kernel

/-- Strip 151. -/
theorem strip_151 : strip 192602439 197300060 16 = true := by decide +kernel

/-- Strip 152. -/
theorem strip_152 : strip 197300060 206695301 16 = true := by decide +kernel

/-- Strip 153. -/
theorem strip_153 : strip 206695301 216090542 16 = true := by decide +kernel

/-- Strip 154. -/
theorem strip_154 : strip 216090542 225485783 16 = true := by decide +kernel

/-- Strip 155. -/
theorem strip_155 : strip 225485783 234881024 16 = true := by decide +kernel

/-- Strip 156. -/
theorem strip_156 : strip 234881024 244276265 16 = true := by decide +kernel

/-- Strip 157. -/
theorem strip_157 : strip 244276265 253671506 16 = true := by decide +kernel

/-- Strip 158. -/
theorem strip_158 : strip 253671506 263066747 16 = true := by decide +kernel

/-- Strip 159. -/
theorem strip_159 : strip 263066747 272461988 16 = true := by decide +kernel

/-- Strip 160. -/
theorem strip_160 : strip 272461988 281857229 16 = true := by decide +kernel

/-- Strip 161. -/
theorem strip_161 : strip 281857229 291252470 16 = true := by decide +kernel

/-- Strip 162. -/
theorem strip_162 : strip 291252470 300647711 16 = true := by decide +kernel

/-- Strip 163. -/
theorem strip_163 : strip 300647711 310042951 16 = true := by decide +kernel

/-- Strip 164. -/
theorem strip_164 : strip 310042951 319438192 16 = true := by decide +kernel

/-- Strip 165. -/
theorem strip_165 : strip 319438192 328833433 16 = true := by decide +kernel

/-- Strip 166. -/
theorem strip_166 : strip 328833433 338228674 16 = true := by decide +kernel

/-- Strip 167. -/
theorem strip_167 : strip 338228674 347623915 16 = true := by decide +kernel

/-- Strip 168. -/
theorem strip_168 : strip 347623915 357019156 16 = true := by decide +kernel

/-- Strip 169. -/
theorem strip_169 : strip 357019156 366414397 16 = true := by decide +kernel

/-- Strips 136–169 of the certificate grid. -/
def grid5 : List (ℕ × ℕ × ℕ) := [
  (126835752, 129184562, 16), (129184562, 131533373, 16), (131533373, 136230993, 16),
  (136230993, 140928614, 16), (140928614, 145626234, 16), (145626234, 150323855, 16),
  (150323855, 155021475, 16), (155021475, 159719096, 16), (159719096, 164416716, 16),
  (164416716, 169114337, 16), (169114337, 173811957, 16), (173811957, 178509578, 16),
  (178509578, 183207198, 16), (183207198, 187904819, 16), (187904819, 192602439, 16),
  (192602439, 197300060, 16), (197300060, 206695301, 16), (206695301, 216090542, 16),
  (216090542, 225485783, 16), (225485783, 234881024, 16), (234881024, 244276265, 16),
  (244276265, 253671506, 16), (253671506, 263066747, 16), (263066747, 272461988, 16),
  (272461988, 281857229, 16), (281857229, 291252470, 16), (291252470, 300647711, 16),
  (300647711, 310042951, 16), (310042951, 319438192, 16), (319438192, 328833433, 16),
  (328833433, 338228674, 16), (338228674, 347623915, 16), (347623915, 357019156, 16),
  (357019156, 366414397, 16)]

theorem all_grid5 : ∀ c ∈ grid5, strip c.1 c.2.1 c.2.2 = true := by
  intro c hc
  simp only [grid5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  exacts [strip_136, strip_137, strip_138, strip_139, strip_140, strip_141, strip_142, strip_143,
    strip_144, strip_145, strip_146, strip_147, strip_148, strip_149, strip_150, strip_151,
    strip_152, strip_153, strip_154, strip_155, strip_156, strip_157, strip_158, strip_159,
    strip_160, strip_161, strip_162, strip_163, strip_164, strip_165, strip_166, strip_167,
    strip_168, strip_169]

end Dockery.Internal.P9K2
