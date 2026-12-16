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

/-- Packed 22-prime factorial remainder checkpoint at the start of chunk 00. -/
def cp00Start : ℕ := 139986182405741757022099390878284088856126649220616838253610366331695910648568539441215750552231673857
/-- Packed 22-prime factorial remainder checkpoint at the end of chunk 00. -/
def cp00End : ℕ := 2078242711578371216423172502068444032699149446684537291702064197847956917586276736651421962429226131470785

theorem chunk_00_ok :
    checkChunk 1 8 2048 cp00Start cp00End = true := by
  decide +kernel

end JSP000328
