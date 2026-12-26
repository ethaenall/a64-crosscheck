-- SPDX-License-Identifier: Apache-2.0
-- Extracted by build_cases.observations from the signed Rattle executables.
import Compiled.Observe

namespace Compiled
open A64

theorem linked_words :
    mainPC = 0x10000c000 ∧ fnPC = 0x10000c77c ∧
    mainWords = #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x1400009c,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800260, 0xd28007a1, 0x940001d5, 0xd2800541,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] ∧
    fnWords = #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x17fffebd,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xa93ddbb5, 0xaa0003f3, 0xaa0103f4, 0xeb01001f,
    0x540000a2, 0xaa1303e1, 0xcb130280, 0xaa0003f5,
    0x14000004, 0xaa1403e1, 0xcb140260, 0xaa0003f5,
    0xaa1503e0, 0xa97ed3b3, 0xa97ddbb5, 0x910003bf,
    0xa8c17bfd, 0xd65f03c0] := by
  decide +kernel

-- base Mach-O SHA-256 82b7727c77c69eb7e5d0ca6f487725aece97a2dc23a3a7425ca2ed031253425c
theorem run_base :
    observe mainWords 0x10000c77c 10 22 11 =
    expected 0x10000c77c 19 61 0x10000c02c 42 := by
  decide +kernel

-- swapped Mach-O SHA-256 5d2934301370bb6e8544cdad225b63c103f4ba0772af35f070dc62eea627195e
theorem run_swapped :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x1400009c,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd28007a0, 0xd2800261, 0x940001d5, 0xd2800541,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c77c 10 21 11 =
    expected 0x10000c77c 61 19 0x10000c02c 42 := by
  decide +kernel

-- equal Mach-O SHA-256 2a43fb490bf99a97395e9aec84a86fa7575283689fa503919d94bf13f3c45722
theorem run_equal :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x1400009c,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800260, 0xd2800261, 0x940001d5, 0xd2800001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c77c 10 21 11 =
    expected 0x10000c77c 19 19 0x10000c02c 42 := by
  decide +kernel

-- mismatch Mach-O SHA-256 a163d614a8bd73bf4146625921feadd94d92d585915b94bee83d9d3bae26821a
theorem run_mismatch :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x1400009c,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800260, 0xd28007a1, 0x940001d5, 0xd2800561,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c77c 10 22 10 =
    expected 0x10000c77c 19 61 0x10000c02c 1 := by
  decide +kernel

-- zero Mach-O SHA-256 4b931976344dac852b1eae2858ca3ca10e9112fc66887f19ec508c4910fde385
theorem run_zero :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x1400009c,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800000, 0xd2800001, 0x940001d5, 0xd2800001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c77c 10 21 11 =
    expected 0x10000c77c 0 0 0x10000c02c 42 := by
  decide +kernel

-- signLt Mach-O SHA-256 cd63dacdcc6e7499d986ef18cf1445f28a31af0ab261258679fb205ee16aeded
theorem run_signLt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x1400009f,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd29fffe0, 0xf2bfffe0, 0xf2dfffe0, 0xf2efffe0,
    0xd2f00001, 0x940001d5, 0xd2800021, 0xeb01001f,
    0x54000081, 0xd2800549, 0xaa0903f3, 0x14000003,
    0xd2800029, 0xaa0903f3, 0xaa1303e0, 0xa97ed3b3,
    0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c788 13 22 11 =
    expected 0x10000c788 9223372036854775807 9223372036854775808 0x10000c038 42 := by
  decide +kernel

-- signGt Mach-O SHA-256 4f1c3182ef8ebc47b4175f7d823e40ff8271bfc71217b4ff5889e681c8d798aa
theorem run_signGt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x1400009f,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2f00000, 0xd29fffe1, 0xf2bfffe1, 0xf2dfffe1,
    0xf2efffe1, 0x940001d5, 0xd2800021, 0xeb01001f,
    0x54000081, 0xd2800549, 0xaa0903f3, 0x14000003,
    0xd2800029, 0xaa0903f3, 0xaa1303e0, 0xa97ed3b3,
    0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c788 13 21 11 =
    expected 0x10000c788 9223372036854775808 9223372036854775807 0x10000c038 42 := by
  decide +kernel

-- wideLt Mach-O SHA-256 76c6ca2de684ab13fb4da389bf1dc65f0c70bf8cdfb229271bc84d94f54e8b9b
theorem run_wideLt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x1400009c,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2800000, 0xd2f00001, 0x940001d5, 0xd2f00001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c77c 10 22 11 =
    expected 0x10000c77c 0 9223372036854775808 0x10000c02c 42 := by
  decide +kernel

-- wideGt Mach-O SHA-256 4f01ebd9087bb5c9cc13d859a68a3ebb90f37ce0fe66841e55908476facd0946
theorem run_wideGt :
    observe #[
    0xd10303e9, 0xeb1c013f, 0x5400004a, 0x1400009c,
    0xa9bf7bfd, 0x910003fd, 0xd102c3ff, 0xa93ed3b3,
    0xd2f00000, 0xd2800001, 0x940001d5, 0xd2f00001,
    0xeb01001f, 0x54000081, 0xd2800549, 0xaa0903f3,
    0x14000003, 0xd2800029, 0xaa0903f3, 0xaa1303e0,
    0xa97ed3b3, 0x910003bf, 0xa8c17bfd, 0xd65f03c0] 0x10000c77c 10 21 11 =
    expected 0x10000c77c 9223372036854775808 0 0x10000c02c 42 := by
  decide +kernel

end Compiled
