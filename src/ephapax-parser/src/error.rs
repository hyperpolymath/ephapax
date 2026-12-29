// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// SPDX-FileCopyrightText: 2025 Jonathan D.A. Jewell

//! Error reporting for the Ephapax parser
//!
//! Uses ariadne for rich, colorful error messages.

use ariadne::{Cache, Color, Label, Report as AriadneReport, ReportKind, Source};
use ephapax_syntax::Span;
use std::fmt;
use thiserror::Error;

/// Parser error types
#[derive(Error, Debug, Clone)]
pub enum ParseError {
    #[error("Lexer error: {0}")]
    Lexer(String),

    #[error("Syntax error: {message}")]
    Syntax { message: String, span: Span },

    #[error("Unexpected end of file")]
    UnexpectedEof { span: Span },

    #[error("Expected {expected}, found {found}")]
    Expected {
        expected: String,
        found: String,
        span: Span,
    },

    /// A declaration annotation that names a property the compiler does
    /// not check (`@total`, `@pure`, `@comptime`). Accepting it would
    /// claim a guarantee that does not hold (v2 plan rung E1).
    #[error("Annotation `@{name}` is not enforced: the compiler does not check it, so it is rejected rather than silently ignored")]
    AnnotationNotEnforced { name: String, span: Span },

    /// Syntax of the v2 design that the parser does not have: `production`
    /// is in part 2 of spec/ephapax-v2-grammar.ebnf with the mark
    /// [UNIMPLEMENTED] (v2 plan rung E7).
    #[error("`{production}` is syntax of the v2 design that is not implemented (see the mark [UNIMPLEMENTED] in spec/ephapax-v2-grammar.ebnf, part 2)")]
    Unimplemented {
        production: &'static str,
        span: Span,
    },

    /// An integer literal outside the I64 range. It used to become 0
    /// without a diagnostic (v2 plan rung E3).
    #[error("Integer literal `{literal}` is out of range for I64 (-9223372036854775808 to 9223372036854775807)")]
    IntegerOutOfRange { literal: String, span: Span },

    /// A program gives its own thing the name of the built-in type.
    #[error("`Secret` is the name of the built-in type for keys, passwords and tokens, so nothing else can have that name. Choose another one, such as `Hidden`")]
    SecretNameTaken { span: Span },

    /// An operation that `Secret` does not have, or one with the wrong
    /// number of arguments.
    #[error("There is no `Secret.{method}` with {arguments} argument(s). A program can only write `Secret.eq(&a, &b)` and `Secret.erase(a)`: it cannot make a secret or read one as text")]
    SecretMethod {
        method: String,
        arguments: usize,
        span: Span,
    },
}

impl ParseError {
    pub fn span(&self) -> Span {
        match self {
            ParseError::Lexer(_) => Span::dummy(),
            ParseError::Syntax { span, .. } => *span,
            ParseError::UnexpectedEof { span } => *span,
            ParseError::Expected { span, .. } => *span,
            ParseError::AnnotationNotEnforced { span, .. } => *span,
            ParseError::IntegerOutOfRange { span, .. } => *span,
            ParseError::Unimplemented { span, .. } => *span,
            ParseError::SecretNameTaken { span } => *span,
            ParseError::SecretMethod { span, .. } => *span,
        }
    }

    /// The error for text that the grammar does not accept.
    pub fn from_pest(error: &pest::error::Error<crate::Rule>, source: &str) -> Self {
        let start = match error.location {
            pest::error::InputLocation::Pos(at) | pest::error::InputLocation::Span((at, _)) => at,
        };
        let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let rest = source.get(start..).unwrap_or_default();
        if rest.split(|c| !word(c)).next() == Some("Secret") {
            let span = Span::new(start, start + "Secret".len());
            return ParseError::SecretNameTaken { span };
        }
        ParseError::Syntax {
            message: error.to_string(),
            span: Span::dummy(),
        }
    }

    /// The error for `Secret.<method>` with this number of arguments.
    pub(crate) fn secret_method(method: &str, arguments: usize, span: Span) -> Self {
        ParseError::SecretMethod {
            method: method.into(),
            arguments,
            span,
        }
    }

    /// Convenience constructor for when a pest iterator is unexpectedly empty.
    /// `context` describes what element was expected (e.g. "expression", "identifier").
    pub fn unexpected_end(_context: &str) -> Self {
        ParseError::UnexpectedEof {
            span: Span::dummy(),
        }
    }

    /// Annotations that name a checked property the compiler does not
    /// enforce. Any of these on a declaration is a parse error.
    pub const UNENFORCED_ANNOTATIONS: &'static [&'static str] = &["total", "pure", "comptime"];

    /// Reject `total`, `pure` or `comptime` with
    /// [`ParseError::AnnotationNotEnforced`] at `span`. Other names are accepted;
    /// acceptance does not mean their properties are enforced.
    pub fn check_annotation(name: &str, span: Span) -> Result<(), ParseError> {
        if Self::UNENFORCED_ANNOTATIONS.contains(&name) {
            Err(ParseError::AnnotationNotEnforced {
                name: name.to_string(),
                span,
            })
        } else {
            Ok(())
        }
    }

    /// Convenience constructor for a missing required element with context.
    pub fn missing(expected: &str) -> Self {
        ParseError::Expected {
            expected: expected.to_string(),
            found: "end of input".to_string(),
            span: Span::dummy(),
        }
    }
}

/// A rendered error report
pub struct Report {
    source_name: String,
    source: String,
    errors: Vec<ParseError>,
}

impl Report {
    pub fn new(
        source_name: impl Into<String>,
        source: impl Into<String>,
        errors: Vec<ParseError>,
    ) -> Self {
        Self {
            source_name: source_name.into(),
            source: source.into(),
            errors,
        }
    }

    /// Print the report to stderr
    pub fn eprint(&self) {
        let mut cache = SingleFileCache::new(&self.source_name, &self.source);

        for error in &self.errors {
            let report = self.build_report(error);
            report.eprint(&mut cache).ok();
        }
    }

    /// Render the report to a string
    pub fn to_string_colored(&self) -> String {
        let mut output = Vec::new();
        let mut cache = SingleFileCache::new(&self.source_name, &self.source);

        for error in &self.errors {
            let report = self.build_report(error);
            report.write(&mut cache, &mut output).ok();
        }

        String::from_utf8(output).unwrap_or_default()
    }

    fn build_report(
        &self,
        error: &ParseError,
    ) -> AriadneReport<'_, (String, std::ops::Range<usize>)> {
        let span = error.span();
        let range = span.start..span.end;
        let location = (self.source_name.clone(), range.clone());

        match error {
            ParseError::Lexer(msg) => {
                AriadneReport::build(ReportKind::Error, self.source_name.clone(), range.start)
                    .with_message("Lexer error")
                    .with_label(
                        Label::new(location)
                            .with_message(msg)
                            .with_color(Color::Red),
                    )
                    .finish()
            }

            ParseError::Syntax { message, .. } => {
                AriadneReport::build(ReportKind::Error, self.source_name.clone(), range.start)
                    .with_message("Syntax error")
                    .with_label(
                        Label::new(location)
                            .with_message(message)
                            .with_color(Color::Red),
                    )
                    .finish()
            }

            ParseError::UnexpectedEof { .. } => {
                AriadneReport::build(ReportKind::Error, self.source_name.clone(), range.start)
                    .with_message("Unexpected end of file")
                    .with_label(
                        Label::new(location)
                            .with_message("expected more input here")
                            .with_color(Color::Red),
                    )
                    .finish()
            }

            ParseError::Expected {
                expected, found, ..
            } => AriadneReport::build(ReportKind::Error, self.source_name.clone(), range.start)
                .with_message(format!("Expected {}", expected))
                .with_label(
                    Label::new(location)
                        .with_message(format!("found {} instead", found))
                        .with_color(Color::Red),
                )
                .finish(),

            ParseError::AnnotationNotEnforced { name, .. } => {
                AriadneReport::build(ReportKind::Error, self.source_name.clone(), range.start)
                    .with_message(format!("Annotation `@{}` is not enforced", name))
                    .with_label(
                        Label::new(location)
                            .with_message("remove it: the compiler does not check this property")
                            .with_color(Color::Red),
                    )
                    .finish()
            }

            ParseError::SecretNameTaken { .. } | ParseError::SecretMethod { .. } => {
                AriadneReport::build(ReportKind::Error, self.source_name.clone(), range.start)
                    .with_message(error.to_string())
                    .with_label(Label::new(location).with_color(Color::Red))
                    .finish()
            }

            ParseError::Unimplemented { production, .. } => {
                AriadneReport::build(ReportKind::Error, self.source_name.clone(), range.start)
                    .with_message(format!("`{}` is not implemented", production))
                    .with_label(
                        Label::new(location)
                            .with_message(
                                "syntax of the v2 design: spec/ephapax-v2-grammar.ebnf, part 2",
                            )
                            .with_color(Color::Red),
                    )
                    .finish()
            }

            ParseError::IntegerOutOfRange { literal, .. } => {
                AriadneReport::build(ReportKind::Error, self.source_name.clone(), range.start)
                    .with_message(format!("Integer literal `{}` is out of range", literal))
                    .with_label(
                        Label::new(location)
                            .with_message(
                                "outside -9223372036854775808 to 9223372036854775807 (I64)",
                            )
                            .with_color(Color::Red),
                    )
                    .finish()
            }
        }
    }

    pub fn has_errors(&self) -> bool {
        !self.errors.is_empty()
    }

    pub fn error_count(&self) -> usize {
        self.errors.len()
    }
}

impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_string_colored())
    }
}

/// Simple cache for a single file
struct SingleFileCache {
    name: String,
    source: Source<String>,
}

impl SingleFileCache {
    fn new(name: &str, source: &str) -> Self {
        Self {
            name: name.to_string(),
            source: Source::from(source.to_string()),
        }
    }
}

impl Cache<String> for SingleFileCache {
    type Storage = String;

    fn fetch(
        &mut self,
        id: &String,
    ) -> Result<&Source<Self::Storage>, Box<dyn std::fmt::Debug + '_>> {
        if id == &self.name {
            Ok(&self.source)
        } else {
            Err(Box::new(format!("Unknown file: {}", id)))
        }
    }

    fn display<'a>(&self, id: &'a String) -> Option<Box<dyn std::fmt::Display + 'a>> {
        Some(Box::new(id.clone()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_report_creation() {
        let errors = vec![ParseError::Syntax {
            message: "test error".to_string(),
            span: Span::new(0, 5),
        }];

        let report = Report::new("test.epx", "hello", errors);
        assert!(report.has_errors());
        assert_eq!(report.error_count(), 1);
    }
}
