/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Certificates.Interval.Eta282.Checker

/-!
# Certificate for Lemma 3.3.3 (`η = 0.282`), part 6: strips 170–202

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

/-- Strip 170. -/
theorem strip_170 : strip 366414397 375809638 16 = true := by decide +kernel

/-- Strip 171. -/
theorem strip_171 : strip 375809638 385204879 16 = true := by decide +kernel

/-- Strip 172. -/
theorem strip_172 : strip 385204879 394600120 16 = true := by decide +kernel

/-- Strip 173. -/
theorem strip_173 : strip 394600120 403995361 16 = true := by decide +kernel

/-- Strip 174. -/
theorem strip_174 : strip 403995361 413390602 16 = true := by decide +kernel

/-- Strip 175. -/
theorem strip_175 : strip 413390602 422785843 16 = true := by decide +kernel

/-- Strip 176. -/
theorem strip_176 : strip 422785843 432181084 16 = true := by decide +kernel

/-- Strip 177. -/
theorem strip_177 : strip 432181084 441576325 16 = true := by decide +kernel

/-- Strip 178. -/
theorem strip_178 : strip 441576325 450971566 16 = true := by decide +kernel

/-- Strip 179. -/
theorem strip_179 : strip 450971566 460366807 16 = true := by decide +kernel

/-- Strip 180. -/
theorem strip_180 : strip 460366807 469762048 16 = true := by decide +kernel

/-- Strip 181. -/
theorem strip_181 : strip 469762048 479157289 16 = true := by decide +kernel

/-- Strip 182. -/
theorem strip_182 : strip 479157289 488552530 16 = true := by decide +kernel

/-- Strip 183. -/
theorem strip_183 : strip 488552530 497947771 16 = true := by decide +kernel

/-- Strip 184. -/
theorem strip_184 : strip 497947771 507343012 16 = true := by decide +kernel

/-- Strip 185. -/
theorem strip_185 : strip 507343012 516738253 16 = true := by decide +kernel

/-- Strip 186. -/
theorem strip_186 : strip 516738253 526133494 16 = true := by decide +kernel

/-- Strip 187. -/
theorem strip_187 : strip 526133494 544923976 32 = true := by decide +kernel

/-- Strip 188. -/
theorem strip_188 : strip 544923976 549621596 16 = true := by decide +kernel

/-- Strip 189. -/
theorem strip_189 : strip 549621596 554319217 16 = true := by decide +kernel

/-- Strip 190. -/
theorem strip_190 : strip 554319217 563714458 32 = true := by decide +kernel

/-- Strip 191. -/
theorem strip_191 : strip 563714458 573109699 32 = true := by decide +kernel

/-- Strip 192. -/
theorem strip_192 : strip 573109699 577807319 32 = true := by decide +kernel

/-- Strip 193. -/
theorem strip_193 : strip 577807319 582504940 32 = true := by decide +kernel

/-- Strip 194. -/
theorem strip_194 : strip 582504940 584853750 32 = true := by decide +kernel

/-- Strip 195. -/
theorem strip_195 : strip 584853750 587202560 32 = true := by decide +kernel

/-- Strip 196. -/
theorem strip_196 : strip 587202560 591900181 64 = true := by decide +kernel

/-- Strip 197. -/
theorem strip_197 : strip 591900181 594248991 64 = true := by decide +kernel

/-- Strip 198. -/
theorem strip_198 : strip 594248991 596597801 64 = true := by decide +kernel

/-- Strip 199. -/
theorem strip_199 : strip 596597801 597772206 64 = true := by decide +kernel

/-- Strip 200. -/
theorem strip_200 : strip 597772206 598946611 64 = true := by decide +kernel

/-- Strip 201. -/
theorem strip_201 : strip 598946611 600121016 128 = true := by decide +kernel

/-- Strip 202. -/
theorem strip_202 : strip 600121016 601295422 128 = true := by decide +kernel

/-- Strips 170–202 of the certificate grid. -/
def grid6 : List (ℕ × ℕ × ℕ) := [
  (366414397, 375809638, 16), (375809638, 385204879, 16), (385204879, 394600120, 16),
  (394600120, 403995361, 16), (403995361, 413390602, 16), (413390602, 422785843, 16),
  (422785843, 432181084, 16), (432181084, 441576325, 16), (441576325, 450971566, 16),
  (450971566, 460366807, 16), (460366807, 469762048, 16), (469762048, 479157289, 16),
  (479157289, 488552530, 16), (488552530, 497947771, 16), (497947771, 507343012, 16),
  (507343012, 516738253, 16), (516738253, 526133494, 16), (526133494, 544923976, 32),
  (544923976, 549621596, 16), (549621596, 554319217, 16), (554319217, 563714458, 32),
  (563714458, 573109699, 32), (573109699, 577807319, 32), (577807319, 582504940, 32),
  (582504940, 584853750, 32), (584853750, 587202560, 32), (587202560, 591900181, 64),
  (591900181, 594248991, 64), (594248991, 596597801, 64), (596597801, 597772206, 64),
  (597772206, 598946611, 64), (598946611, 600121016, 128), (600121016, 601295422, 128)]

theorem all_grid6 : ∀ c ∈ grid6, strip c.1 c.2.1 c.2.2 = true := by
  intro c hc
  simp only [grid6, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl
  exacts [strip_170, strip_171, strip_172, strip_173, strip_174, strip_175, strip_176, strip_177,
    strip_178, strip_179, strip_180, strip_181, strip_182, strip_183, strip_184, strip_185,
    strip_186, strip_187, strip_188, strip_189, strip_190, strip_191, strip_192, strip_193,
    strip_194, strip_195, strip_196, strip_197, strip_198, strip_199, strip_200, strip_201,
    strip_202]

end Dockery.Internal.P9K2
