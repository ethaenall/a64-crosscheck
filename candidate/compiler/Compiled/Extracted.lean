-- SPDX-License-Identifier: Apache-2.0
-- Extracted by build_cases.observations from the signed Rattle executables.
import Compiled.Observe

namespace Compiled
open A64

theorem linked_words :
    mainPC = 0x10000c000 ∧ fnPC = 0x10000c7cc ∧
    mainWords = #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800260, 0xd28007a1, 0x940001e9, 0xd2800541,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] ∧
    fnWords = #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x17fffeb5,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xa93ddbb5, 0xaa0003f3, 0xaa0103f4, 0xeb01001f,
    0x540000a2, 0xaa1303e1, 0xcb130280, 0xaa0003f5,
    0x14000004, 0xaa1403e1, 0xcb140260, 0xaa0003f5,
    0xaa1503e0, 0xa97ed3b3, 0xa97ddbb5, 0x910003bf,
    0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

-- base Mach-O SHA-256 7a2487637b11a14574b993c84da874c0713eb057d464bf76a8b751b5b595d359
theorem run_base :
    observe mainWords 0x10000c7cc 10 22 11 =
    expected 0x10000c7cc 19 61 0x10000c02c 42 := by
  decide +kernel

-- swapped Mach-O SHA-256 974aa39ffdaa514435a3251ba80575e81b5762223777f4dc67ea4bab67564dea
theorem run_swapped :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd28007a0, 0xd2800261, 0x940001e9, 0xd2800541,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c7cc 10 21 11 =
    expected 0x10000c7cc 61 19 0x10000c02c 42 := by
  decide +kernel

-- equal Mach-O SHA-256 77ac80b65998a6fb10a7f605bce7e15c62a3b694541afd93d058150d95d86b82
theorem run_equal :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800260, 0xd2800261, 0x940001e9, 0xd2800001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c7cc 10 21 11 =
    expected 0x10000c7cc 19 19 0x10000c02c 42 := by
  decide +kernel

-- mismatch Mach-O SHA-256 0519f21f75f52225be80a93289c483cd3a7c4435df9985687a4c41d46f38bd01
theorem run_mismatch :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800260, 0xd28007a1, 0x940001e9, 0xd2800561,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c7cc 10 22 10 =
    expected 0x10000c7cc 19 61 0x10000c02c 1 := by
  decide +kernel

-- zero Mach-O SHA-256 082fa76ce22eb3d2b111816c952e475b6a3e2e0a3b9bfd414981e4d39990df55
theorem run_zero :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800000, 0xd2800001, 0x940001e9, 0xd2800001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c7cc 10 21 11 =
    expected 0x10000c7cc 0 0 0x10000c02c 42 := by
  decide +kernel

-- signLt Mach-O SHA-256 60d3aeaad06dc6f77d67f526a6d8a34a9d81e8716c7c7318c2e70842386aefdc
theorem run_signLt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x140000ab,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd29fffe0, 0xf2bfffe0, 0xf2dfffe0, 0xf2efffe0,
    0xd2f00001, 0x940001e9, 0xd2800021, 0xeb01001f,
    0x54000081, 0xd2800549, 0xaa0903f3, 0x14000003,
    0xd2800029, 0xaa0903f3, 0xaa1303e0, 0xa97ed3b3,
    0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c7d8 13 22 11 =
    expected 0x10000c7d8 9223372036854775807 9223372036854775808 0x10000c038 42 := by
  decide +kernel

-- signGt Mach-O SHA-256 de881f07ca2a8a0becc567b756ac6ab3421d48e0284dab9dc1e6bed7019eaf98
theorem run_signGt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x140000ab,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2f00000, 0xd29fffe1, 0xf2bfffe1, 0xf2dfffe1,
    0xf2efffe1, 0x940001e9, 0xd2800021, 0xeb01001f,
    0x54000081, 0xd2800549, 0xaa0903f3, 0x14000003,
    0xd2800029, 0xaa0903f3, 0xaa1303e0, 0xa97ed3b3,
    0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c7d8 13 21 11 =
    expected 0x10000c7d8 9223372036854775808 9223372036854775807 0x10000c038 42 := by
  decide +kernel

-- wideLt Mach-O SHA-256 7f288b1c85abb2552803ded5ed1785741ad1c3f469766f190aa60e9be939537a
theorem run_wideLt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800000, 0xd2f00001, 0x940001e9, 0xd2f00001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c7cc 10 22 11 =
    expected 0x10000c7cc 0 9223372036854775808 0x10000c02c 42 := by
  decide +kernel

-- wideGt Mach-O SHA-256 1e8f42f2e13a0d3f59b87a5935daab4f591c0cc7582ed9d44162e4945f76335d
theorem run_wideGt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2f00000, 0xd2800001, 0x940001e9, 0xd2f00001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c7cc 10 21 11 =
    expected 0x10000c7cc 9223372036854775808 0 0x10000c02c 42 := by
  decide +kernel

end Compiled
