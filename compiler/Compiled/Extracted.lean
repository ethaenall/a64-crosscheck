-- SPDX-License-Identifier: Apache-2.0
-- Extracted by build_cases.observations from the signed Rattle executables.
import Compiled.Observe

namespace Compiled
open A64

theorem linked_words :
    mainPC = 0x10000c000 ∧ fnPC = 0x10000c784 ∧
    mainWords = #[
    0xd10303e9, 0xeb1c013f, 0x54000042, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800260, 0xd28007a1, 0x940001d7, 0xd2800541,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] ∧
    fnWords = #[
    0xd10303e9, 0xeb1c013f, 0x54000042, 0x17fffec7,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xa93ddbb5, 0xaa0003f3, 0xaa0103f4, 0xeb01001f,
    0x540000a2, 0xaa1303e1, 0xcb130280, 0xaa0003f5,
    0x14000004, 0xaa1403e1, 0xcb140260, 0xaa0003f5,
    0xaa1503e0, 0xa97ed3b3, 0xa97ddbb5, 0x910003bf,
    0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

-- base Mach-O SHA-256 aa47856b95e55bc7619882cb9c6a9ab927ada54bfed9414e1a75ba1f33780479
theorem run_base :
    observe mainWords 0x10000c784 10 22 11 =
    expected 0x10000c784 19 61 0x10000c02c 42 := by
  decide +kernel

-- swapped Mach-O SHA-256 c9a8dc3fa838b83f8dfde82598a9986cebe9dead3a4a7ab68cd194e67a2636bd
theorem run_swapped :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x54000042, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd28007a0, 0xd2800261, 0x940001d7, 0xd2800541,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c784 10 21 11 =
    expected 0x10000c784 61 19 0x10000c02c 42 := by
  decide +kernel

-- equal Mach-O SHA-256 d9e4f8b7168f355d1943e5e3341a06fa8a5047a123b8206b45d64867f8781834
theorem run_equal :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x54000042, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800260, 0xd2800261, 0x940001d7, 0xd2800001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c784 10 21 11 =
    expected 0x10000c784 19 19 0x10000c02c 42 := by
  decide +kernel

-- mismatch Mach-O SHA-256 cebad642396a0f5d304919f1ef7061718a2722acaab5203ad44483e6adc637c7
theorem run_mismatch :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x54000042, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800260, 0xd28007a1, 0x940001d7, 0xd2800561,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c784 10 22 10 =
    expected 0x10000c784 19 61 0x10000c02c 1 := by
  decide +kernel

-- zero Mach-O SHA-256 3f4dcbf32d5327a04c55f72d52fef635bb47da56fa0da4f8e165e07d502807d9
theorem run_zero :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x54000042, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800000, 0xd2800001, 0x940001d7, 0xd2800001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c784 10 21 11 =
    expected 0x10000c784 0 0 0x10000c02c 42 := by
  decide +kernel

-- signLt Mach-O SHA-256 c7e5b09599539c4f5e3b6c27c6d86969657cdf7be6a3ad75066851bf25e0fb24
theorem run_signLt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x54000042, 0x140000ab,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd29fffe0, 0xf2bfffe0, 0xf2dfffe0, 0xf2efffe0,
    0xd2f00001, 0x940001d7, 0xd2800021, 0xeb01001f,
    0x54000081, 0xd2800549, 0xaa0903f3, 0x14000003,
    0xd2800029, 0xaa0903f3, 0xaa1303e0, 0xa97ed3b3,
    0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c790 13 22 11 =
    expected 0x10000c790 9223372036854775807 9223372036854775808 0x10000c038 42 := by
  decide +kernel

-- signGt Mach-O SHA-256 658bc4624b9a3fd2ee4ad0c6d2b5b035243600f9b10f35b4a7825526a463fb78
theorem run_signGt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x54000042, 0x140000ab,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2f00000, 0xd29fffe1, 0xf2bfffe1, 0xf2dfffe1,
    0xf2efffe1, 0x940001d7, 0xd2800021, 0xeb01001f,
    0x54000081, 0xd2800549, 0xaa0903f3, 0x14000003,
    0xd2800029, 0xaa0903f3, 0xaa1303e0, 0xa97ed3b3,
    0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c790 13 21 11 =
    expected 0x10000c790 9223372036854775808 9223372036854775807 0x10000c038 42 := by
  decide +kernel

-- wideLt Mach-O SHA-256 a141bf5a5c83421b8e3fe5c3ee21cc75c79fff53df242e3ec7573eb4e17ae143
theorem run_wideLt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x54000042, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800000, 0xd2f00001, 0x940001d7, 0xd2f00001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c784 10 22 11 =
    expected 0x10000c784 0 9223372036854775808 0x10000c02c 42 := by
  decide +kernel

-- wideGt Mach-O SHA-256 807717dd5920e8916873b1c0c6c9e82fa60fd7c462773d28747ee69db86eec7f
theorem run_wideGt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x54000042, 0x140000a8,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2f00000, 0xd2800001, 0x940001d7, 0xd2f00001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c784 10 21 11 =
    expected 0x10000c784 9223372036854775808 0 0x10000c02c 42 := by
  decide +kernel

end Compiled
