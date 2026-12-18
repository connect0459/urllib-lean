# Guarantees and limits

What the library is checked against and what is machine-checked. The conformance numbers come from the tests run by `lake test`, and the proofs are checked by `lake build`.

## Conformance

The URL parser passes every test of `urltestdata.json` of the Web Platform Tests (899 tests, with `href`, each component, and `origin` compared). The URL Pattern implementation passes 365 of the 369 tests of `urlpatterntestdata.json` (the other four carry a lone surrogate, which a Lean string cannot hold), all 25 tests of the compare data, all 19 tests of the generate data, and the `hasRegExpGroups` tests; `generate` and `compareComponent` are defined by those tentative tests, not by the standard. The setters pass every test of `setters_tests.json` (278 tests), and the host handling passes `toascii.json` through the URL parser and the `host` and `hostname` setters. UTS #46 is checked against every line of `IdnaTestV2.txt` of Unicode 18.0.0 (except two lines with unpaired surrogates, which a Lean string cannot hold) under four flag settings.

## Proved properties

All proofs are checked by Lean; no `sorry` or additional axiom is used.

- `Punycode.decode_encode`: `decode (encode s) = .ok s` for every string.
- `Punycode.encode_isAscii`: the output of `encode` is ASCII.
- `Punycode.reference_encode_eq`: the scanning encoder of RFC 3492 equals `encode`.
- `PercentEncoding.percentDecode_utf8PercentEncode`: decoding after encoding restores the input when `%` is in the set or absent from the input (unconditionally for the component set).
- `PercentEncoding.utf8DecodeWithoutBom_toUTF8`: UTF-8 decoding inverts `String.toUTF8` for every string.
- `FormUrlencoded.parse_serialize`: `parse (serialize pairs) = pairs` for every list of name-value pairs, whatever code points they contain.
- `SearchParams.sort_perm`, `sort_sorted`, `sort_stable`, and `sort_idempotent`: `sort` reorders the pairs, orders the names by UTF-16 code units, keeps pairs with equal names in their original order, and sorting twice equals sorting once.
- `Url.serialize_of_host` and `Url.serialize_of_opaque_path`: the layout of the serialization (scheme, authority or opaque path, query, fragment). Re-parse stability of the serializer is covered by tests only.
- `PercentEncoding.utf8PercentEncode_wellEncoded`: the output is a sequence of unencoded characters and `%XX` escapes.
- `Host.Ipv4.parse_serialize` and `Host.Ipv6.parse_serialize`: parsing the serialization of an address returns the address.
- `Idna.toAsciiChars_idempotent`: processing the result of a successful UTS #46 ToASCII again returns it unchanged.
- `Idna.toAsciiChars_ok_clean`: the result of a successful ToASCII consists of ASCII code points that the mapping table keeps as is.
- `Idna.nfc_ascii`: Normalization Form C does not change an ASCII string.
- `Host.parse_serialize_of_parse`: a successfully parsed host re-parses to itself after serialization.

## Limits of the regular expression engine

URL Pattern compiles the regular expression groups of a pattern with `Urllib.Regex`, which implements the unicode-sets mode of JavaScript regular expressions to the extent the URL Pattern tests need it: literals and escapes, classes with ranges, nested classes, subtraction and intersection, alternation, capturing, named and non-capturing groups, greedy and lazy quantifiers, anchors, word boundaries, and case folding of ASCII letters. Lookahead, lookbehind, backreferences, Unicode property escapes (`\p{...}`), and class strings (`\q{...}`) are reported as unsupported, so a pattern that uses them fails to construct. Case-insensitive matching folds ASCII letters only.
