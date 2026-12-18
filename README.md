# urllib-lean

[![CI](https://github.com/connect0459/urllib-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/connect0459/urllib-lean/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](https://github.com/connect0459/urllib-lean/blob/main/LICENSE)

A WHATWG-compliant URL and URLPattern library for Lean 4.

Implements the [URL Standard](https://url.spec.whatwg.org/) and [URL Pattern Standard](https://urlpattern.spec.whatwg.org/) with the vendored WPT (Web Platform Tests) data suites run in full.

## Packages

| Module | Main declarations |
| :--- | :--- |
| `Urllib.Punycode` | `encode : String → String`, `decode : String → Except DecodeError String` |
| `Urllib.PercentEncoding` | `EncodeSet`, `utf8PercentEncode`, `percentEncodeBytes`, `percentDecode`, `utf8DecodeWithoutBom`, `utf8DecodeWithoutBomOrFail` |
| `Urllib.FormUrlencoded` | `parse : String → Pairs`, `parseBytes`, `serialize : Pairs → String` |
| `Urllib.SearchParams` | `ofString`, `append`, `delete`, `get`, `getAll`, `has`, `set`, `sort` (UTF-16 order), `toString` |
| `Urllib.Idna` | `toAscii`, `toUnicode` (UTS #46, nontransitional, Unicode 18.0.0), `Idna.Options`, `Options.whatwg` |
| `Urllib.Unicode.Normalization` | `nfc` (Normalization Form C) |
| `Urllib.Url` | `Url` record (`scheme`, `username`, `password`, `host`, `port`, `path`, `query`, `fragment`), `Url.serialize`, and the getters `protocol`, `hostWithPort`, `hostname`, `portText`, `pathname`, `search`, `hash` |
| `Urllib.Url.Parser` | `Url.parse (input : String) (base : Option Url)`, `Url.origin`, `Url.ParseError` |
| `Urllib.Url.Setters` | `Url.setProtocol`, `setUsername`, `setPassword`, `setHost`, `setHostname`, `setPort`, `setPathname`, `setSearch`, `setHash` (each returns a new `Url`), `Url.setHref`, `Url.canParse`, `Url.join`, `Url.searchParams`, `Url.withSearchParams`, `Url.updateSearchParams` |
| `Urllib.Regex` | `Regex.Regex.compile (pattern : String) (ignoreCase : Bool)`, `Regex.exec`, `Regex.test`: a backtracking engine for the JavaScript regular expression subset that URL Pattern needs |
| `Urllib.UrlPattern` | `UrlPattern.create (input : Input) (baseUrl : Option String) (options : UrlPatternOptions)`, `exec`, `test`, `hasRegexpGroups`, `generate`, `compareComponent`, `Init`, `Input` |
| `Urllib.Host` | `Host`, `Host.parse (input : String) (isOpaque : Bool)`, `Host.serialize`, `Host.Ipv4`, `Host.Ipv6` |

Domains follow the domain parser of the URL Standard: an ASCII domain is only lowercased (for web compatibility), and any other domain is processed with UTS #46 (nontransitional processing, `CheckHyphens` off, `CheckBidi` and `CheckJoiners` on, STD3 rules and DNS length checks off); a failure is reported as `Host.Error.idna`. The Unicode data tables are generated from Unicode 18.0.0 by `scripts/generate_unicode_data.py` and committed.

## Status

Pre-release (v0.1.0 in preparation). Nothing is published yet.

| Component | State |
| :--- | :--- |
| Punycode (RFC 3492) with a round-trip proof | Done |
| Percent-encoding and host parsing | Done |
| form-urlencoded | Done |
| URLSearchParams (standalone) | Done |
| UTS #46 (IDNA) | Done |
| URL parser, setters, and WPT conformance | Done (`urltestdata.json`, `setters_tests.json`, and `toascii.json` pass; the `urlsearchparams-*` and `url-searchparams` tests are carried over, including the binding) |
| URL Pattern Standard | Done (`urlpatterntestdata.json` passes; see the limits of the regular expression engine below) |

v0.1.0 will be released once all of the above are implemented.

## Installation

Once published, add the package to your `lakefile.toml`:

```toml
[[require]]
name = "Urllib"
scope = "connect0459"
```

## Usage

```lean
import Urllib
open Urllib

#eval Punycode.encode "münchen"                -- "mnchen-3ya"
#eval Punycode.decode "mnchen-3ya"             -- Except.ok "münchen"

#eval PercentEncoding.utf8PercentEncode .path "a b/ü?"   -- "a%20b/%C3%BC%3F"
#eval PercentEncoding.utf8DecodeWithoutBom
  (PercentEncoding.percentDecodeString "%E3%81%82%20b")  -- "あ b"
#eval PercentEncoding.percentEncodeBytes .path (ByteArray.mk #[0x61, 0x20, 0xFF])  -- "a%20%FF"
#eval PercentEncoding.utf8DecodeWithoutBomOrFail (ByteArray.mk #[0xFF])  -- none

#eval FormUrlencoded.parse "a=b+c&d=%41"        -- [("a", "b c"), ("d", "A")]
#eval FormUrlencoded.serialize [("a b", "c&d")] -- "a+b=c%26d"

#eval Idna.toAscii (Idna.Options.whatwg false) "bücher.de"  -- Except.ok "xn--bcher-kva.de"
#eval (Idna.toUnicode (Idna.Options.whatwg false) "xn--bcher-kva.de").1  -- "bücher.de"

#eval (Url.parse "HTTP://u@H:80/a/./b/../c?q#f").map Url.serialize
                                               -- Except.ok "http://u@h/a/c?q#f"

#eval ((Url.parse "http://h:8080/a?q").map fun u => (u.setPort "80").setHash "x y").map Url.serialize
                                               -- Except.ok "http://h/a?q#x%20y"

#eval Host.parse "EXAMPLE.com" false           -- Except.ok (Host.domain "example.com")
#eval Host.parse "faß.de" false                -- Except.ok (Host.domain "xn--fa-hia.de")
#eval (Host.parse "0x7f.1" false).map Host.serialize     -- Except.ok "127.0.0.1"
#eval (Host.parse "[2001:db8:0:0:1:0:0:1]" false).map Host.serialize
                                               -- Except.ok "[2001:db8::1:0:0:1]"
```

## Limits of the regular expression engine

URL Pattern compiles the regular expression groups of a pattern with `Urllib.Regex`, which implements the unicode-sets mode of JavaScript regular expressions to the extent the URL Pattern tests need it: literals and escapes, classes with ranges, nested classes, subtraction and intersection, alternation, capturing, named and non-capturing groups, greedy and lazy quantifiers, anchors, word boundaries, and case folding of ASCII letters. Lookahead, lookbehind, backreferences, Unicode property escapes (`\p{...}`), and class strings (`\q{...}`) are reported as unsupported, so a pattern that uses them fails to construct. Case-insensitive matching folds ASCII letters only.

## Compliance

The URL parser passes every test of `urltestdata.json` of the Web Platform Tests (899 tests, with `href`, each component, and `origin` compared). The URL Pattern implementation passes 365 of the 369 tests of `urlpatterntestdata.json` (the other four carry a lone surrogate, which a Lean string cannot hold), all 25 tests of the compare data, all 19 tests of the generate data, and the `hasRegExpGroups` tests; `generate` and `compareComponent` are defined by those tentative tests, not by the standard. The setters pass every test of `setters_tests.json` (278 tests), and the host handling passes `toascii.json` through the URL parser and the `host` and `hostname` setters. UTS #46 is checked against every line of `IdnaTestV2.txt` of Unicode 18.0.0 (except two lines with unpaired surrogates, which a Lean string cannot hold) under four flag settings.

### Proved properties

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

## Documentation

Every public declaration carries a doc-string. Proofs live in the `Spec` module next to each implementation module.

- [docs/coverage.md](https://github.com/connect0459/urllib-lean/blob/main/docs/coverage.md): Coverage measurement and accepted gaps

## Contributing

See [CONTRIBUTING.md](https://github.com/connect0459/urllib-lean/blob/main/CONTRIBUTING.md).

## License

[Apache-2.0](https://github.com/connect0459/urllib-lean/blob/main/LICENSE)
