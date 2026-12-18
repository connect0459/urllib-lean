# urllib-lean

[![CI](https://github.com/connect0459/urllib-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/connect0459/urllib-lean/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](https://github.com/connect0459/urllib-lean/blob/main/LICENSE)

A WHATWG-compliant URL and URLPattern library for Lean 4.

Implements the [URL Standard](https://url.spec.whatwg.org/) and [URL Pattern Standard](https://urlpattern.spec.whatwg.org/) and runs the data suites of the Web Platform Tests (WPT) against them; see [docs/guarantees.md](https://github.com/connect0459/urllib-lean/blob/main/docs/guarantees.md) for what passes.

## Packages

| Module | Purpose |
| :--- | :--- |
| `Urllib.Url`, `Urllib.Url.Parser`, `Urllib.Url.Setters` | URL record, basic URL parser, setters, and helpers (`canParse`, `join`, `searchParams`) |
| `Urllib.UrlPattern`, `Urllib.Regex` | URL Pattern matching and the regular expression engine behind it |
| `Urllib.Host` | Host parser and serializer (domain, IPv4, IPv6, opaque, empty) |
| `Urllib.Idna` | UTS #46 `toAscii` / `toUnicode` (Unicode 18.0.0) |
| `Urllib.SearchParams`, `Urllib.FormUrlencoded` | URLSearchParams operations and `application/x-www-form-urlencoded` |
| `Urllib.PercentEncoding`, `Urllib.Punycode` | Percent-encoding sets and Punycode (RFC 3492) |

## Installation

Add the package to your `lakefile.toml`:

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

## Documentation

- [docs/ARCHITECTURE.md](https://github.com/connect0459/urllib-lean/blob/main/docs/ARCHITECTURE.md): module structure and invariants
- [docs/guarantees.md](https://github.com/connect0459/urllib-lean/blob/main/docs/guarantees.md): WPT conformance, proved properties, and the limits of the regular expression engine
- [docs/coverage.md](https://github.com/connect0459/urllib-lean/blob/main/docs/coverage.md): coverage measurement and accepted gaps

Every public declaration carries a doc-string; the rest is in the source.

## Contributing

See [CONTRIBUTING.md](https://github.com/connect0459/urllib-lean/blob/main/CONTRIBUTING.md).

## License

[Apache-2.0](https://github.com/connect0459/urllib-lean/blob/main/LICENSE)
