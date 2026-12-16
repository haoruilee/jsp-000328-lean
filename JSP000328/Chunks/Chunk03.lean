/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import JSP000328.SieveCore

set_option autoImplicit false

namespace JSP000328

/-- Packed 22-prime factorial remainder checkpoint at the start of chunk 03. -/
def cp03Start : ℕ := 482809073547584569173785939273021387859961760873345207768716521769230036269115405703080919911898898782501
/-- Packed 22-prime factorial remainder checkpoint at the end of chunk 03. -/
def cp03End : ℕ := 8262154449569172078088073231169055718941696675330147055431687765159310548200257454354296815818776779536

theorem chunk_03_ok :
    checkChunk 6145 6145 8192 cp03Start cp03End = true := by
  decide +kernel

end JSP000328
